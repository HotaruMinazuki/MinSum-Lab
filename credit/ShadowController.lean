import RepresentativeInput

/-! Virtual heap controller for physical LSM compaction. This version
does not build logical frozen surfaces or keep them in the cursor. -/
namespace Ticket.Dyadic.Shadow
open Machine Machine.Raw Machine.Raw.Fractional Machine.Leftist.View

structure Cursor where
  live : Leftist.Controller
  cache : Cached.Cache
deriving Repr

def bare (c : Quick.Cursor) : Cursor := ⟨c.live,c.cache⟩

def begin : Cursor := bare Quick.begin

def step (k : LSM.Schema) (c : Cursor) (i : Nat) (fresh : IDs)
    (row : Nat → Nat) : Cursor :=
  let ids := c.live.seen ++ fresh
  let pay := Cached.refresh c.cache i ids row
  let fees := Cached.adjusted (some k) ids (Cached.lookup pay)
  ⟨Leftist.next c.live i fresh fees,pay⟩

def scan (k : LSM.Schema) (obs : Answers) (c : Cursor) (i : Nat) :
    List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let next := step k c i fresh (obs i)
    expose next.live.stack :: scan k obs next (i+1) xs

def plan (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  scan k obs begin 0 xs

theorem step_eq (k : LSM.Schema) (c : Quick.Cursor) (i : Nat) (fresh : IDs)
    (row : Nat → Nat) :
    step k (bare c) i fresh row = bare (Quick.step (some k) c i fresh row) := rfl

theorem simulate {xs rem : List IDs} {obs : Answers} {c : Quick.Cursor} {i : Nat}
    (ok : Quick.Good xs obs i c) (nd : (c.live.seen ++ rem.flatten).Nodup)
    (remaining : xs.drop i = rem) (k : LSM.Schema) :
    let fs := scan k obs (bare c) i rem
    Reorder fs (fastConsume (Cached.source (some k) xs obs) i (Quick.live c) rem) ∧
      Quick.scan (some k) obs c i rem = LSM.projectFrom k xs i c.slots fs := by
  induction rem generalizing i c with
  | nil => exact ⟨.nil,rfl⟩
  | cons fresh rem ih =>
    have len := congrArg List.length remaining
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at remaining
    obtain ⟨head,tail⟩ := List.cons.inj remaining
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    rw [row] at nd ⊢
    obtain ⟨now,later⟩ := Leftist.split_ids nd
    obtain ⟨good,next⟩ := Quick.step_eq ok inside now (some k)
    let r := Quick.step (some k) c i (get xs i) (obs i)
    obtain ⟨rel,eq⟩ := ih good later tail
    simp only [scan,step_eq]
    constructor
    · rw [fastConsume,← next]
      exact .cons (expose_perm _) rel
    · have seen : c.live.seen ++ get xs i = arrived xs i :=
        by rw [ok.seen,arrived_step inside]
      have slots : r.slots = LSM.evolve k (arrived xs i) c.slots (expose r.live.stack) := by
        rw [← seen]; rfl
      rw [Quick.scan,eq]
      let fs := scan k obs (bare r) (i+1) rem
      change LSM.display r.slots :: LSM.projectFrom k xs (i+1) r.slots fs =
        LSM.projectFrom k xs i c.slots (expose r.live.stack::fs)
      rw [LSM.projectFrom,slots]

theorem certified {xs : List IDs} (u : Raw.valid xs) (k : LSM.Schema) (obs : Answers) :
    Whole.Certified xs (plan k xs obs) ∧
    Quick.projected k xs obs = LSM.project k xs (plan k xs obs) := by
  obtain ⟨rel,output⟩ := simulate (Quick.initial xs obs) (rem:=xs) u List.drop_zero k
  exact ⟨Whole.certify u ((Whole.rational xs (Cached.source (some k) xs obs)).perm .nil rel),output⟩

theorem aligned {xs : List IDs} {k : LSM.Schema} (ord : LSM.Ordered k xs) (u : Raw.valid xs)
    (obs : Answers) : LSM.Surface.Aligned k xs (plan k xs obs) (Latest.output k xs obs) := by
  obtain ⟨cert,output⟩ := certified u k obs
  rw [Latest.output,output]
  exact LSM.Surface.Aligned.trim ord u cert

theorem input_le {xs : List IDs} {k : LSM.Schema} (ord : LSM.Ordered k xs) (u : Raw.valid xs)
    (obs : Answers) (fee : Retirement.Tariff) :
    Retirement.representative k (plan k xs obs) fee (Latest.output k xs obs) ≤
      Retirement.input fee (Latest.output k xs obs) :=
  Retirement.representative_le (aligned ord u obs) ord fee

theorem scan_causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers}
    {c : Quick.Cursor} {i n : Nat} (ok : Leftist.Good i c.live)
    (u : (c.live.seen ++ xs.flatten).Nodup)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (keys : ∀ j, j < n → LSM.Match k l (c.live.seen ++ arrived xs j))
    (seen : ∀ j, j < n → ∀ x ∈ c.live.seen ++ arrived xs j, obs (i+j) x = data (i+j) x) :
    (scan k obs (bare c) i xs).take n = (scan l data (bare c) i ys).take n := by
  induction n generalizing xs ys c i with
  | zero => simp only [List.take_zero]
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases ys with
      | nil => contradiction
      | cons b ys =>
        rw [List.take_succ_cons,List.take_succ_cons] at same
        obtain ⟨rfl,tail⟩ := List.cons.inj same
        obtain ⟨now,later⟩ := Leftist.split_ids u
        have key : LSM.Match k l (c.live.seen ++ a) := by
          simpa only [arrived,List.take_succ_cons,List.take_zero,List.flatten_cons,
            List.flatten_nil,List.append_nil] using keys 0 (Nat.zero_lt_succ _)
        have input : ∀ x ∈ c.live.seen ++ a, obs i x = data i x := by
          simpa only [arrived,List.take_succ_cons,List.take_zero,List.flatten_cons,
            List.flatten_nil,List.append_nil,Nat.add_zero] using seen 0 (Nat.zero_lt_succ _)
        obtain ⟨eq,good⟩ := Quick.step_match (k:=some k) (l:=some l) ok now key input
        have moreKeys : ∀ j, j < n → LSM.Match k l ((c.live.seen ++ a) ++ arrived xs j) := by
          intro j hj
          simpa only [arrived,List.take_succ_cons,List.flatten_cons,List.append_assoc]
            using keys (j+1) (Nat.succ_lt_succ hj)
        have moreRows : ∀ j, j < n → ∀ x ∈ (c.live.seen ++ a) ++ arrived xs j,
            obs (i+1+j) x = data (i+1+j) x := by
          intro j hj
          rw [Nat.add_right_comm]
          simpa only [arrived,List.take_succ_cons,List.flatten_cons,List.append_assoc,Nat.add_assoc]
            using seen (j+1) (Nat.succ_lt_succ hj)
        have rest := ih (xs:=xs) (ys:=ys) (c:=Quick.step (some k) c i a (obs i)) (i:=i+1)
          good later (Nat.le_of_succ_le_succ lh) (Nat.le_of_succ_le_succ rh)
          tail moreKeys moreRows
        simp only [scan,List.take_succ_cons,step_eq,← eq,rest]

theorem causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : Raw.valid xs) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (plan k xs obs).take n = (plan l ys data).take n := by
  apply scan_causal (c:=Quick.begin) Leftist.start_good u lh rh same keys
  intro i hi
  rw [Nat.zero_add]
  exact seen i hi

#print axioms causal
#print axioms simulate
#print axioms certified
#print axioms aligned
#print axioms input_le
end Ticket.Dyadic.Shadow
