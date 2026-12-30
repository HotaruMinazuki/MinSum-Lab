import TrimGrow

namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Machine.Raw.Fractional Dyadic Changing

abbrev rate (xs : List IDs) (obs : Answers) (q : Nat) := numerator (tape xs obs) q
def atGrid (xs : List IDs) (obs : Answers) (q n : Nat) := boundary xs (rate xs obs q) q n

variable {xs : List IDs} {obs : Answers} {n q d : Nat}

theorem sub (nz : 0<q) {r : Nat} (le : n≤r) :
    atGrid xs obs q n=boundary (xs.take r) (rate xs obs q) q n :=
  boundary_seen nz (by simp [List.take_take,Nat.min_eq_left le]) (fun _ _ => rfl)

theorem prefix_ok (xs : List IDs) (obs : Answers) (nz : 0<q)
    (dvd : ∀ i, i<n → den xs i ∣ q) :
    Active (xs.take n) (rate xs obs q) ∧ Falling (xs.take n) (rate xs obs q) := by
  constructor
  · intro i hi x _
    rw [List.length_take] at hi
    exact Nat.mul_pos (clip_positive xs obs i x) (ratio_pos nz (dvd i (by omega)))
  · apply fall_units (fall_take (decreases xs obs) n)
    intro i hi x _
    rw [List.length_take] at hi
    exact dvd i (by omega)

theorem lift_grid (obs : Answers) (u : valid xs) (len : n≤xs.length)
    (nz : 0<q) (pos : 0<d) (step : q ∣ d) (dvd : ∀ i, i<n → den xs i ∣ q) :
    (atGrid xs obs q n).map (Dilate.pool (d/q)) = atGrid xs obs d n := by
  obtain ⟨act,fall⟩ := prefix_ok xs obs nz dvd
  have h := boundary_scale (n:=n) nz (ratio_pos pos step) (valid_take u n)
    act fall (by rw [List.length_take]; omega)
  rw [Nat.mul_div_cancel' step] at h
  rw [sub nz (Nat.le_refl _),sub pos (Nat.le_refl _),← h]
  apply boundary_seen pos rfl
  intro i hi
  funext x
  apply Nat.mul_right_cancel (den_pos xs i)
  change (tape xs obs i x).units q * _ * (tape xs obs i x).den =
    (tape xs obs i x).units d * (tape xs obs i x).den
  rw [Nat.mul_right_comm,Fee.exact_units (dvd i hi),Fee.exact_units (Nat.dvd_trans (dvd i hi) step),
    Nat.mul_assoc,Nat.mul_div_cancel' step]

theorem grid_step (obs : Answers) (u : valid xs) (inside : n<xs.length) :
    Cursor.step (Dyadic.clip xs obs n) n (den xs n) (Raw.get xs n)
      ⟨cut (Dyadic.clip xs obs n) (atGrid xs obs (den xs n) n),[]⟩ =
      ⟨atGrid xs obs (den xs n) (n+1),[]⟩ := by
  have nz := den_pos xs n
  obtain ⟨act,fall⟩ := prefix_ok (n:=n+1) xs obs nz
    (fun i hi => divisible xs (by omega))
  have h := advance_boundary (n:=n) nz (valid_take u (n+1)) act fall
    (by rw [List.length_take]; omega)
  have eq : rate xs obs (den xs n) n=Dyadic.clip xs obs n := by
    funext x
    change Dyadic.clip xs obs n x * (den xs n / den xs n) = _
    rw [Nat.div_self nz,Nat.mul_one]
  have same : (xs.take (n+1)).take (n+1)=xs.take (n+1) := by rw [List.take_take,Nat.min_self]
  rw [eq,get_prefix same _ (Nat.lt_succ_self n)] at h
  rw [sub nz (Nat.le_succ n),sub nz (Nat.le_refl _)]
  exact h

#print axioms lift_grid
#print axioms grid_step
end Ticket.Threshold.Pieces
