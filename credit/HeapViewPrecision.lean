import HeapViewLSM
import HeapPrecision

/-! The finite observation controller with heap-order output in both
modes. On live traces, it never sorts an untouched heap for display. -/
namespace Ticket.Dyadic.Quick
open Machine Machine.Raw Machine.Raw.Fractional Machine.Leftist.View

abbrev Cursor := Heaped.Cursor
abbrev Mode := Cached.Mode
abbrev begin := Heaped.begin
abbrev width := Heaped.width
abbrev materialize := Heaped.materialize

def decideStep (mode : Mode) (c : Cursor) (i : Nat) (fresh : IDs)
    (pay : Cached.Cache) : Cursor :=
  let ids := c.live.seen ++ fresh
  let next := Leftist.next c.live i fresh (Cached.adjusted mode ids (Cached.lookup pay))
  let slots := match mode with
    | none => []
    | some k => LSM.evolve k ids c.slots (expose next.stack)
  ⟨next,pay,slots⟩

def step (mode : Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  decideStep mode c i fresh (materialize c i fresh row)

def display (mode : Mode) (c : Cursor) :=
  match mode with
  | none => expose c.live.stack
  | some _ => LSM.display c.slots

def scan (mode : Mode) (obs : Answers) (c : Cursor) (i : Nat) :
    List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let next := step mode c i fresh (obs i)
    display mode next :: scan mode obs next (i+1) xs

def output (k : Mode) (xs : List IDs) (obs : Answers) := scan k obs begin 0 xs
def raw (xs : List IDs) (obs : Answers) := output none xs obs
def projected (k : LSM.Schema) (xs : List IDs) (obs : Answers) := output (some k) xs obs

def live (c : Cursor) := c.live.stackState.live

theorem supported {c : Cursor} {i : Nat} (ok : Leftist.Good i c.live) :
    Cached.Supported (live c) := by
  intro x hx
  have h : 0 < (contents (files (Leftist.banks c.live.stack))).count x :=
    List.count_pos_iff.mpr hx
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le h (ok.holds.usage x))

structure Good (xs : List IDs) (obs : Answers) (i : Nat) (c : Cursor) : Prop where
  heap : Leftist.Good i c.live
  seen : c.live.seen = (xs.take i).flatten
  ready : Cached.Ready xs obs c.cache i

theorem initial (xs : List IDs) (obs : Answers) : Good xs obs 0 begin :=
  ⟨Leftist.start_good,by simp [begin,Heaped.begin,Leftist.start],Cached.ready_initial _ _⟩

theorem step_eq {xs : List IDs} {obs : Answers} {c : Cursor} {i : Nat}
    (ok : Good xs obs i c) (inside : i < xs.length) (nd : (c.live.seen ++ get xs i).Nodup)
    (mode : Mode) :
    let r := step mode c i (get xs i) (obs i)
    Good xs obs (i+1) r ∧
    live r = fastUpdate (live c) i (get xs i) (Cached.source mode xs obs i) := by
  let ids := c.live.seen ++ get xs i
  let pay := materialize c i (get xs i) (obs i)
  let p := Cached.adjusted mode ids (Cached.lookup pay)
  have seen : ids = arrived xs i := by rw [← arrived_step inside,← ok.seen]
  have matchFees : ∀ x ∈ (live c).seen ++ get xs i, p x = Cached.source mode xs obs i x := by
    intro x hx
    have mem : x ∈ ids := hx
    have eq : Cached.lookup pay x = tape xs obs i x := by
      have h : Cached.lookup pay x = Cached.price pay (obs i) x :=
        Cached.lookup_seen (c:=⟨live c,c.cache,[]⟩) mem
      rw [h]
      change Cached.price (Cached.refresh c.cache i ids (obs i)) (obs i) x = _
      rw [seen,Cached.price_eq ok.ready]
    cases mode <;> simp only [p,Cached.adjusted,eq,seen,Cached.source,LSM.Stream.virtualPrice]
  have direct := (Cached.update_local (i:=i) (fresh:=get xs i) (supported ok.heap) matchFees).2
  obtain ⟨stack,next⟩ := Leftist.next_eq ok.heap nd p
  have ord : Stack.Good i c.live.stackState := ⟨ok.heap.well.cache,ok.heap.pos,ok.heap.well.order⟩
  have old := (Stack.next_eq ord (get xs i) p).1
  have cache : Cached.Ready xs obs pay (i+1) := by
    change Cached.Ready xs obs (Cached.refresh c.cache i ids (obs i)) (i+1)
    rw [seen]
    exact Cached.ready_next ok.ready
  exact ⟨⟨next,seen,cache⟩,(congrArg Stack.Controller.live stack).trans (old.trans direct)⟩

theorem simulate {xs rem : List IDs} {obs : Answers} {c : Cursor} {i : Nat}
    (ok : Good xs obs i c) (nd : (c.live.seen ++ rem.flatten).Nodup)
    (remaining : xs.drop i = rem) (mode : Mode) :
    ∃ fs, Reorder fs (fastConsume (Cached.source mode xs obs) i (live c) rem) ∧
      scan mode obs c i rem = Cached.translate mode xs i c.slots fs := by
  induction rem generalizing i c with
  | nil => exact ⟨[],.nil,by cases mode <;> rfl⟩
  | cons fresh rem ih =>
    have len := congrArg List.length remaining
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at remaining
    obtain ⟨head,tail⟩ := List.cons.inj remaining
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    rw [row] at nd ⊢
    obtain ⟨now,later⟩ := Leftist.split_ids nd
    obtain ⟨good,next⟩ := step_eq ok inside now mode
    let r := step mode c i (get xs i) (obs i)
    obtain ⟨fs,rel,eq⟩ := ih good later tail
    refine ⟨expose r.live.stack :: fs,?_,?_⟩
    · rw [fastConsume,← next]
      exact .cons (expose_perm _) rel
    · rw [scan,eq]
      cases mode with
      | none => rfl
      | some k =>
        have seen : c.live.seen ++ get xs i = arrived xs i :=
          by rw [ok.seen,arrived_step inside]
        have slots : r.slots = LSM.evolve k (arrived xs i) c.slots (expose r.live.stack) := by
          rw [← seen]; rfl
        change LSM.display r.slots :: LSM.projectFrom k xs (i+1) r.slots fs =
          LSM.projectFrom k xs i c.slots (expose r.live.stack::fs)
        rw [LSM.projectFrom,slots]

theorem raw_perm {xs : List IDs} (u : Raw.valid xs) (obs : Answers) :
    Reorder (raw xs obs) (plan xs obs) := by
  obtain ⟨fs,rel,eq⟩ := simulate (initial xs obs) (rem:=xs) u List.drop_zero none
  rw [raw,output,eq]
  exact rel

theorem projected_perm {xs : List IDs} (u : Raw.valid xs) (k : LSM.Schema) (obs : Answers) :
    Reorder (projected k xs obs) (physical k xs obs) := by
  obtain ⟨fs,rel,eq⟩ := simulate (initial xs obs) (rem:=xs) u List.drop_zero (some k)
  have good := (accelerated_five u (LSM.Stream.fall_virtual (k:=k) (decreases xs obs))).1
  rw [projected,output,eq]
  exact rel.project u k good

theorem raw_score {xs : List IDs} (u : Raw.valid xs) (obs : Answers) (p : Path.Input) (q : Nat) :
    Raw.score p q (raw xs obs) = Raw.score p q (plan xs obs) :=
  (raw_perm u obs).score p q

theorem projected_score {xs : List IDs} (u : Raw.valid xs) (k : LSM.Schema) (obs : Answers)
    (p : Nat → Nat → Nat) (q : Nat) :
    LSM.score k p q (projected k xs obs) = LSM.score k p q (physical k xs obs) :=
  (projected_perm u k obs).lsmScore k p q

theorem raw_five {xs : List IDs} (u : Raw.valid xs) (obs : Answers) :
    Raw.Competitive xs (dynamic xs (posted xs obs) (posted_fall xs obs)) (den xs xs.length)
      (raw xs obs) :=
  (raw_perm u obs).competitive (accelerated_at (den_pos _ _) u (decreases _ _) (compatible _ _))

theorem projected_five {xs : List IDs} {k : LSM.Schema} (u : Raw.valid xs)
    (ord : LSM.Ordered k xs) (obs : Answers) :
    Raw.Covers xs (projected k xs obs) ∧ ∀ cmp, Raw.Covers xs cmp →
      LSM.score k (posted xs obs) (den xs xs.length) (projected k xs obs) ≤
      5*LSM.score k (posted xs obs) (den xs xs.length) cmp := by
  obtain ⟨legal,bound⟩ :=
    LSM.Stream.five_at (den_pos xs xs.length) u ord (decreases xs obs) (compatible xs obs)
  refine ⟨(projected_perm u k obs).covers legal,?_⟩
  intro cmp hc
  rw [projected_score u]
  exact bound cmp hc

#print axioms step_eq
#print axioms simulate
#print axioms raw_perm
#print axioms projected_perm
#print axioms raw_score
#print axioms projected_score
#print axioms raw_five
#print axioms projected_five
end Ticket.Dyadic.Quick

