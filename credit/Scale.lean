import ZeroBlock
import Endpoint

/-! Refining the time grid by a positive integer and multiplying all
numerators by the same factor leaves the complete endpoint output intact.
An induction on whole coarse ticks also proves that the intervening fine
frames are exact repetitions, including during zero-price epochs. -/
namespace Ticket.Machine.Scale

def prices (k : Nat) (p : Nat → Nat → Nat) (u : Nat) := price k (p (u/k))

def pad (k : Nat) (fs : List Path.Frame) := fs.flatMap (List.replicate k)

theorem interior {k t j : Nat} (pos : 0 < k) (lo : t*k+1 ≤ j) (hi : j < (t+1)*k) :
    j/k = t ∧ j%k ≠ 0 := by
  have low := (Nat.le_div_iff_mul_le pos).mpr (show t*k ≤ j by omega)
  have high := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have quotient : j/k = t := by omega
  refine ⟨quotient,?_⟩
  intro zero
  have split := Nat.mod_add_div j k
  rw [zero,quotient,Nat.mul_comm k t] at split
  omega

theorem block {k : Nat} (pos : 0 < k) {m : Model} {s : Clocks} {t : Nat}
    {bs : List Bank} {ins : Nat → IDs} (st : State m s t bs)
    (birth : Arrival m t (ins t)) (inside : t < m.horizon) (r : Nat) :
    run (prices k m.price) (expand k ins) (t*k) (bs.map (bank k)) (k+r) =
      List.replicate k (cover (advance m t (ins t) bs)) ++
        run (prices k m.price) (expand k ins) ((t+1)*k)
          ((advance m t (ins t) bs).map (bank k)) r := by
  obtain ⟨zs,rest,q,free,first,last⟩ := block_shape pos st birth inside
  let u := t*k+1
  let n := k-1
  have toEnd : u+n = (t+1)*k := by unfold u n; rw [Nat.succ_mul]; omega
  have back : n+1 = k := by unfold n; omega
  have all : ∀ j, u ≤ j → j < u+n →
      expand k ins j = [] ∧ total (prices k m.price j) zs = 0 := by
    intro j lo hi
    rw [toEnd] at hi
    obtain ⟨quot,rem⟩ := interior pos lo hi
    rw [expand,if_neg rem,prices,quot]
    exact ⟨rfl,free⟩
  have tail := quiet_run (show Quiet (u+n) rest by rw [toEnd]; exact q) all r
  rw [toEnd] at tail
  have same : cover (archive u zs rest) = cover (advance m t (ins t) bs) := by
    rw [archive_cover u ((t+1)*k), ← last,cover_scale]
  have price0 : prices k m.price (t*k) = price k (m.price t) := by
    rw [prices,Nat.mul_div_cancel t pos]
  have batch0 : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t pos]
  have reps : List.replicate k (cover (advance m t (ins t) bs)) =
      cover (advance m t (ins t) bs)::List.replicate n (cover (advance m t (ins t) bs)) :=
    (congrArg (fun l => List.replicate l (cover (advance m t (ins t) bs))) back.symm).trans
      List.replicate_succ
  rw [show k+r = (n+r)+1 by omega,run,price0,batch0,first,tail,← last,
      cover_scale,same,reps,List.cons_append]

theorem run_scale {k : Nat} (pos : 0 < k) {m : Model} {s : Clocks} {t n : Nat}
    {bs : List Bank} {ins : Nat → IDs}
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    (st : State m s t bs) (stop : t+n ≤ m.horizon) :
    run (prices k m.price) (expand k ins) (t*k) (bs.map (bank k)) (n*k) =
      pad k (run m.price ins t bs n) := by
  induction n generalizing s t bs with
  | zero => simp [run,pad]
  | succ n ih =>
    have inside : t < m.horizon := by omega
    have batch := arrival t inside
    have next := (one_tick st batch inside).next
    rw [show (n+1)*k = k+n*k by rw [Nat.succ_mul,Nat.add_comm],
        block pos st batch inside,ih next (by omega),run]
    rfl


theorem split_mod {k : Nat} (pos : 0 < k) (q t : Nat) :
    t%(q*k) = 0 ↔ t%k = 0 ∧ (t/k)%q = 0 := by
  constructor
  · intro zero
    obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero zero
    rw [hz,show q*k*z = z*q*k by rw [Nat.mul_comm _ z,Nat.mul_assoc],
        Nat.mul_mod_left,Nat.mul_div_cancel _ pos,Nat.mul_mod_left]
    exact ⟨rfl,rfl⟩
  · rintro ⟨low,high⟩
    obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero high
    have eq := Nat.mod_add_div t k
    rw [low,Nat.zero_add,hz,← Nat.mul_assoc,Nat.mul_comm k q] at eq
    exact Nat.mod_eq_zero_of_dvd ⟨z,eq.symm⟩

theorem expand_expand {k : Nat} (pos : 0 < k) (q : Nat) (ins : Nat → IDs) :
    expand k (expand q ins) = expand (q*k) ins := by
  funext t
  simp only [expand,split_mod pos q t]
  by_cases low : t%k = 0
  · simp [low,Nat.div_div_eq_div_mul,Nat.mul_comm k q]
  · simp [low]

theorem prices_grid {q k : Nat} (pos : 0 < q) (up : 0 < k) (p : Path.Input) :
    prices k (p.grid q pos).price =
      ((p.scaled k).grid (q*k) (Nat.mul_pos pos up)).price := by
  funext t x
  change p.price (t/k/q) x*k = p.price (t/(q*k)) x*k
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm k q]

theorem ticks_scale {q k : Nat} (pos : 0 < q) (up : 0 < k) {p : Path.Input}
    {ins : Nat → IDs} (arr : Batches p ins) :
    ticks ((p.scaled k).grid (q*k) (Nat.mul_pos pos up)) (expand (q*k) ins) =
      pad k (ticks (p.grid q pos) (expand q ins)) := by
  let m := p.grid q pos
  have full := run_scale up (grid_input pos arr) (initial m)
    (n:=m.horizon) (by simp [m])
  have h : m.horizon*k = ((p.scaled k).grid (q*k) (Nat.mul_pos pos up)).horizon :=
    Nat.mul_assoc _ _ _
  rw [h,Nat.zero_mul,List.map_nil,expand_expand up,show m.price = (p.grid q pos).price by rfl,
    prices_grid pos up p] at full
  exact full

theorem view_pad {k u : Nat} (within : u < k) (fs : List Path.Frame) (j : Nat) :
    Path.view (pad k fs) (j*k+u) = Path.view fs j := by
  induction fs generalizing j with
  | nil => simp [Path.view,pad]
  | cons f fs ih =>
    have hs : pad k (f::fs) = List.replicate k f ++ pad k fs := rfl
    rw [hs]
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,Path.view,List.getElem?_append_left (by simpa using within),
        List.getElem?_replicate,if_pos within]
      rfl
    | succ j =>
      rw [Path.view_succ,← ih j,Path.view,Path.view,
        List.getElem?_append_right (by rw [List.length_replicate,Nat.succ_mul]; omega),
        List.length_replicate,Nat.succ_mul,show j*k+k+u-k = j*k+u by omega]

theorem state_pad {k : Nat} (up : 0 < k) (fs : List Path.Frame) (t : Nat) :
    Path.state (pad k fs) (t*k) = Path.state fs t := by
  cases t with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j =>
    rw [Nat.succ_mul,show j*k+k = j*k+(k-1)+1 by omega,Path.state,Path.state]
    exact view_pad (by omega) _ _

theorem sample_pad {k : Nat} (up : 0 < k) (fs : List Path.Frame) (q i n : Nat) :
    Path.sampleFrom (q*k) (pad k fs) i n = Path.sampleFrom q fs i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Path.sampleFrom,Path.sampleFrom,← Nat.mul_assoc,state_pad up,ih]

end Ticket.Machine.Scale

namespace Ticket.Machine

theorem online_scale {q k : Nat} (pos : 0 < q) (up : 0 < k) {p : Path.Input}
    {ins : Nat → IDs} (arr : Batches p ins) :
    online (p.scaled k) ins (q*k) (Nat.mul_pos pos up) = online p ins q pos := by
  rw [online,online,Scale.ticks_scale pos up arr]
  exact Scale.sample_pad up _ q 0 p.steps

#print axioms Ticket.Machine.Scale.run_scale
#print axioms Ticket.Machine.Scale.ticks_scale
#print axioms Ticket.Machine.online_scale
end Ticket.Machine

