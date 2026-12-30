import HeapTracePrecision
import HeapTraceScale

/-! The finite-quotation implementation changes its active grid at
most logarithmically many times in the number of steps and versions. -/
namespace Ticket.Dyadic.Trace
open Machine Machine.Raw Machine.Raw.Fractional Machine.Leftist.Trace

def gridLog (go : Routine) (k : Mode) (obs : Answers) (c : Cursor) (i : Nat) :
    List IDs → List Leftist.Deck
  | [] => []
  | fresh::xs =>
    let r := go k c i fresh (obs i)
    change c.live.stack c.live.grid r.live.grid ++ gridLog go k obs r (i+1) xs

def grids (go : Routine) (k : Mode) (xs : List IDs) (obs : Answers) :=
  gridLog go k obs Heaped.begin 0 xs

theorem gridLog_eq {go : Routine} {c : Cursor} {xs rem : List IDs} {obs : Answers} {i : Nat}
    (ok : Conforms go) (seen : c.live.seen = (xs.take i).flatten)
    (ready : Cached.Ready xs obs c.cache i) (remaining : xs.drop i = rem) (k : Mode) :
    gridLog go k obs c i rem = scales (source k xs obs) i c.live rem := by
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
    rw [gridLog,scales,ih ids cache tail,move,current_eq seen ready inside]

theorem grid_eq {go : Routine} (ok : Conforms go) (k : Mode) (xs : List IDs)
    (obs : Answers) : grids go k xs obs = history xs (source k xs obs) :=
  gridLog_eq (c:=Heaped.begin) (i:=0) ok (by simp [Heaped.begin,Leftist.start])
    (Cached.ready_initial _ _) List.drop_zero k

theorem grid_bits (k : Mode) (xs : List IDs) (obs : Answers) :
    (resolution xs (source k xs obs)).log2 ≤ bits xs xs.length := by
  have ok : Compatible xs (source k xs obs) (den xs xs.length) := by
    intro i hi x hx
    have d := divisible xs (Nat.le_of_lt hi)
    cases k with
    | none => exact d
    | some k =>
      simp only [source,Cached.adjusted]
      split <;> exact d
  have dvd := resolution_least ok
  have cap := Nat.le_of_dvd (den_pos _ _) dvd
  exact (Nat.le_log2 (Nat.ne_of_gt (den_pos xs xs.length))).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (resolution_pos _ _))) cap)
    |> fun h => by simpa only [den,Nat.log2_two_pow] using h

theorem grid_bound {go : Routine} (ok : Conforms go) (k : Mode) (xs : List IDs)
    (obs : Answers) :
    let m := total ticket xs
    let b := bits xs xs.length
    let visitsAt := grids go k xs obs
    visitsAt.length ≤ b ∧ total copies visitsAt ≤ 2*m*b ∧ total visits visitsAt ≤ (4*m+2)*b := by
  rw [grid_eq ok]
  obtain ⟨count,stored,work⟩ := scale_bound xs (source k xs obs)
  have n := grid_bits k xs obs
  exact ⟨Nat.le_trans count n,Nat.le_trans stored (Nat.mul_le_mul_left _ n),
    Nat.le_trans work (Nat.mul_le_mul_left _ n)⟩

/-- A joint account of the comparison and rescaling work for the active
control path. Quotation materialization and LSM projection are separate. -/
theorem controller {go : Routine} {xs : List IDs} (ok : Conforms go) (u : Raw.valid xs)
    (k : Mode) (obs : Answers) :
    let m := total ticket xs
    let b := bits xs xs.length
    let z := run go k xs obs
    let g := grids go k xs obs
    z.length ≤ 24*xs.length + 46*m ∧
    total paid z ≤ 2*m ∧ total tests z ≤ 4*m*(2*m+1).log2 ∧
    g.length ≤ b ∧ total copies g ≤ 2*m*b ∧ total visits g ≤ (4*m+2)*b :=
  ⟨call_bound ok u k obs,paid_bound ok k xs obs,key_bound ok k xs obs,grid_bound ok k xs obs⟩

#print axioms grid_eq
#print axioms grid_bits
#print axioms grid_bound
#print axioms controller
end Ticket.Dyadic.Trace

