import TrimCompare

/-! Exact constants with finite precision. First combine all comparison
columns launched simultaneously, then spend the saved query on both
rounding the column charges and rounding the birth deposit. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

variable {xs : List IDs} {p r : Nat → Nat → Nat} {q : Nat}
  {err f : Nat → Nat} {cmp : List Path.Frame}

theorem after_rounding (nz : 0<q) (u : valid xs) (active : Active xs p)
    (fall : Falling xs p) (down : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    (room : Fuse.Room xs err q)
    (low : Floor ((dynamic xs p fall).grid q nz) f)
    (live : ∃ x, birth xs x < xs.length) (cover : Raw.Covers xs cmp) :
    let m := (dynamic xs p fall).grid q nz
    let final := placed (floor_model m f) (expand q (Raw.get xs)) 0 (xs.length*q)
    let out := online xs p q
    score (dynamic xs p fall) q out + final ≤
      deposits xs r down q nz + 3*score (dynamic xs r down) q cmp ∧
    Path.build (dynamic xs p fall) out + final ≤
      deposits xs r down q nz + 2*score (dynamic xs r down) q cmp := by
  let a := dynamic xs p fall
  let d := dynamic xs r down
  let m := a.grid q nz
  let final := placed (floor_model m f) (expand q (Raw.get xs)) 0 (xs.length*q)
  have gap : Fuse.Deficit xs a d err := step
  obtain ⟨cols,ok,paid⟩ := Fuse.compressed (p:=a) (r:=d) nz u rfl gap
    (dynamic_original.mpr cover) (dynamic_original.mpr cover) rfl
  have saving := column_saving nz (dynamic_batches u) (grid_active nz active fall) low live ok
  change score a q (online xs p q) + final + q ≤ deposits xs p fall q nz + 3*cost m cols ∧
    Path.build a (online xs p q) + final + q ≤ deposits xs p fall q nz + 2*cost m cols at saving
  change cost m cols ≤ score d q cmp + Fuse.debit xs err 0 xs.length at paid
  have birth := cost_error nz u fall down step
  unfold Fuse.Room at room
  change score a q (online xs p q) + final ≤ deposits xs r down q nz + 3*score d q cmp ∧
    Path.build a (online xs p q) + final ≤ deposits xs r down q nz + 2*score d q cmp
  omega

theorem fixed_round (nz : 0<q) (u : valid xs) (active : Active xs p)
    (fall : Falling xs p)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, f x ≤ p i x ∧ p i x ≤ f x + err i)
    (room : Fuse.Room xs err q) (cover : Raw.Covers xs cmp) :
    score (dynamic xs p fall) q (online xs p q) ≤ 3*score (fixed xs f) q cmp ∧
    Path.build (dynamic xs p fall) (online xs p q) ≤ 2*score (fixed xs f) q cmp := by
  by_cases live : ∃ x, birth xs x < xs.length
  · have low : Floor ((dynamic xs p fall).grid q nz) f := by
      intro j hj x hx
      have before : j/q < xs.length := (Nat.div_lt_iff_lt_mul nz).mpr hj
      exact (step _ before x ((in_universe before).mpr ((Nat.le_div_iff_mul_le nz).mpr hx))).1
    have down : Falling xs (fun _ => f) := fun _ _ _ => Nat.le_refl _
    have both := after_rounding nz u active fall down
      (fun i hi x hx => (step i hi x hx).2) room low live cover
    let v := deposits xs (fun _ => f) down q nz
    change score (dynamic xs p fall) q (online xs p q) + v ≤ v + 3*score (fixed xs f) q cmp ∧
      Path.build (dynamic xs p fall) (online xs p q) + v ≤ v + 2*score (fixed xs f) q cmp at both
    omega
  · have nil := no_input nz u active fall live
    unfold score at nil ⊢
    omega

theorem dynamic_round (nz : 0<q) (u : valid xs) (active : Active xs p)
    (fall : Falling xs p) (down : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    (room : Fuse.Room xs err q) (cover : Raw.Covers xs cmp) :
    score (dynamic xs p fall) q (online xs p q) ≤
      4*Path.build (dynamic xs r down) cmp + 3*(Path.reads cmp*q) ∧
    Path.build (dynamic xs p fall) (online xs p q) ≤
      3*Path.build (dynamic xs r down) cmp + 2*(Path.reads cmp*q) := by
  by_cases live : ∃ x, birth xs x < xs.length
  · have both := after_rounding nz u active fall down step room (f:=fun _ => 0)
      (fun _ _ _ _ => Nat.zero_le _) live cover
    have bound : deposits xs r down q nz ≤ Path.build (dynamic xs r down) cmp :=
      mandatory nz (dynamic_batches u) (dynamic_original.mpr cover)
    unfold score at both ⊢
    omega
  · have nil := no_input nz u active fall live
    unfold score at nil ⊢
    omega

#print axioms after_rounding
#print axioms fixed_round
#print axioms dynamic_round
end Ticket.Threshold.Changing
