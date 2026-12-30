import HeapTraceCount
import HeapViewCausal

/-! The cost traces for the two finite-quotation controllers agree with
the rational controller instantiated at the actual finite table. This is
the schedule's control path only. Enumeration is an independent output cost. -/
namespace Ticket.Dyadic.Trace
open Machine Machine.Raw Machine.Raw.Fractional Machine.Leftist.Trace

abbrev Cursor := Heaped.Cursor
abbrev Mode := Cached.Mode
abbrev Routine := Mode → Cursor → Nat → IDs → (Nat → Nat) → Cursor

def current (k : Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  Cached.adjusted k (c.live.seen ++ fresh) (Cached.lookup (Heaped.materialize c i fresh row))

def Conforms (go : Routine) :=
  ∀ k c i fresh row,
    (go k c i fresh row).live = Leftist.next c.live i fresh (current k c i fresh row) ∧
    (go k c i fresh row).cache = Heaped.materialize c i fresh row

theorem quick : Conforms Quick.step := fun _ _ _ _ _ => ⟨rfl,rfl⟩
theorem heaped : Conforms Heaped.step := fun _ _ _ _ _ => ⟨rfl,rfl⟩

def record (go : Routine) (k : Mode) (obs : Answers) (c : Cursor) (i : Nat) :
    List IDs → Log
  | [] => []
  | fresh::xs =>
    round c.live i fresh (current k c i fresh (obs i)) ++
      record go k obs (go k c i fresh (obs i)) (i+1) xs

def run (go : Routine) (k : Mode) (xs : List IDs) (obs : Answers) :=
  record go k obs Heaped.begin 0 xs

/-- The finite lookup returns zero off the support, including in raw mode. -/
def source (k : Mode) (xs : List IDs) (obs : Answers) : Tape :=
  fun i => Cached.adjusted k (arrived xs i)
    (fun x => ⟨if x ∈ arrived xs i then clip xs obs i x else 0,den xs i,den_pos xs i⟩)

theorem current_eq {c : Cursor} {xs : List IDs} {obs : Answers} {i : Nat}
    (seen : c.live.seen = (xs.take i).flatten) (ready : Cached.Ready xs obs c.cache i)
    (inside : i < xs.length) (k : Mode) :
    current k c i (get xs i) (obs i) = source k xs obs i := by
  have ids : c.live.seen ++ get xs i = arrived xs i := by rw [seen,arrived_step inside]
  simp only [current,source,Heaped.materialize,ids]
  apply congrArg (Cached.adjusted k (arrived xs i))
  funext x
  rw [Cached.lookup,Cached.refresh_get,Cached.restrict_eq ready]
  by_cases mem : x ∈ arrived xs i
  · rw [if_pos mem,if_pos mem]; rfl
  · rw [if_neg mem,if_neg mem]; rfl

theorem record_eq {go : Routine} {c : Cursor} {xs rem : List IDs} {obs : Answers} {i : Nat}
    (ok : Conforms go) (seen : c.live.seen = (xs.take i).flatten)
    (ready : Cached.Ready xs obs c.cache i) (remaining : xs.drop i = rem) (k : Mode) :
    record go k obs c i rem = Leftist.Trace.audit (source k xs obs) i c.live rem := by
  induction rem generalizing c i with
  | nil => rfl
  | cons fresh rem ih =>
    have len := congrArg List.length remaining
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at remaining
    obtain ⟨head,tail⟩ := List.cons.inj remaining
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    rw [row]
    obtain ⟨move,pay⟩ := ok k c i (get xs i) (obs i)
    let r := go k c i (get xs i) (obs i)
    have known : c.live.seen ++ get xs i = arrived xs i := by rw [seen,arrived_step inside]
    have ids : r.live.seen = (xs.take (i+1)).flatten := by
      rw [show r.live = _ from move]
      exact known
    have cache : Cached.Ready xs obs r.cache (i+1) := by
      rw [show r.cache = _ from pay,Heaped.materialize,known]
      exact Cached.ready_next ready
    rw [record,Leftist.Trace.audit,ih ids cache tail,move,current_eq seen ready inside]

theorem exact_log {go : Routine} (ok : Conforms go) (k : Mode) (xs : List IDs)
    (obs : Answers) : run go k xs obs = ledger xs (source k xs obs) :=
  record_eq (c:=Heaped.begin) (i:=0) ok (by simp [Heaped.begin,Leftist.start])
    (Cached.ready_initial _ _) List.drop_zero k

theorem same (k : Mode) (xs : List IDs) (obs : Answers) :
    run Quick.step k xs obs = run Heaped.step k xs obs := by
  rw [exact_log quick,exact_log heaped]

theorem paid_bound {go : Routine} (ok : Conforms go) (k : Mode) (xs : List IDs)
    (obs : Answers) :
    total paid (run go k xs obs) ≤ 2*total ticket xs := by
  rw [exact_log ok]
  exact Nat.le_trans (Nat.le_add_right _ _) (nonempty _ _)

theorem key_bound {go : Routine} (ok : Conforms go) (k : Mode) (xs : List IDs)
    (obs : Answers) :
    let m := total ticket xs
    total tests (run go k xs obs) ≤ 4*m*(2*m+1).log2 := by
  rw [exact_log ok]
  exact Leftist.Trace.comparisons _ _

theorem call_bound {go : Routine} {xs : List IDs} (ok : Conforms go) (u : Raw.valid xs)
    (k : Mode) (obs : Answers) :
    (run go k xs obs).length ≤ 24*xs.length + 46*total ticket xs := by
  rw [exact_log ok]
  exact Nat.le_trans (Nat.le_add_right _ _) (all_calls u _)

#print axioms exact_log
#print axioms same
#print axioms paid_bound
#print axioms key_bound
#print axioms call_bound
end Ticket.Dyadic.Trace

