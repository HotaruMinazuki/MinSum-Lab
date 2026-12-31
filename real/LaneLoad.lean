import WindowMass

/-! Transfer demand of coarsened dyadic stages. All constants count BOTH
directions. The hypotheses describe the local source partition, not an
a priori service deadline or an assumed global competitive ratio. -/
namespace Ticket.Staged
open Finset

structure Witness (B k G T total : ℕ) where
  lo : ℕ
  hi : ℕ
  span : ℕ
  slices : ℕ
  frontier : ℕ
  middle : ℕ
  old : ℕ
  new : ℕ
  terminal : ℕ
  nonempty : 0 < lo
  duration : hi ≤ 2*T
  coarse : 2*hi ≤ (G+1)*lo
  range : span ≤ 4*T
  split : slices*(k*G*lo) ≤ k*G*lo + 4*span
  edge : frontier ≤ (B+2)*(2*k*hi) + B*span
  groups : middle ≤ 4*frontier
  distinct : new ≤ B*span
  disjoint : old ≤ span + 2*k*G*hi*slices
  paid : terminal ≤ 4*(old+new)
  directions : total ≤ 2*(middle+terminal)

variable {B k G T j a u H n : ℕ}

theorem intermediate {front mid : ℕ} (b : 1 ≤ B) (bg : B ≤ G) (speed : 1 ≤ k)
    (dur : u ≤ 2*T) (rg : H ≤ 4*T)
    (mass : front ≤ (B+2)*(2*k*u) + B*H) (cost : mid ≤ 4*front) :
    mid ≤ 64*k*G*T := by
  have low : B+2 ≤ 3*G := by omega
  have group : B ≤ k*G := bg.trans (by simpa using Nat.mul_le_mul_right G speed)
  have f := Nat.mul_le_mul low (Nat.mul_le_mul_left (2*k) dur)
  have g := Nat.mul_le_mul group rg
  linarith only [mass,cost,f,g]

theorem boundary (pos : 0 < a) (b : 1 ≤ B) (bg : B ≤ G) (speed : 1 ≤ k)
    (dur : u ≤ 2*T) (rg : H ≤ 4*T)
    (coarse : 2*u ≤ (G+1)*a)
    (split : j*(k*G*a) ≤ k*G*a + 4*H) :
    2*k*G*u*j ≤ 36*k*G*T := by
  have ga : 1 ≤ G := b.trans bg
  have amp : G ≤ k*G := by simpa using Nat.mul_le_mul_right G speed
  have uma : u ≤ k*G*a := by
    have h := Nat.mul_le_mul_right a (show G+1 ≤ 2*(k*G) by omega)
    linarith only [coarse,h]
  have use := Nat.mul_le_mul uma rg
  have left := Nat.mul_le_mul_left u split
  have span := Nat.mul_le_mul_left (k*G*a) dur
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [use,left,span]

theorem terminal {old young out : ℕ} (pos : 0 < a) (b : 1 ≤ B) (bg : B ≤ G)
    (speed : 1 ≤ k) (dur : u ≤ 2*T) (rg : H ≤ 4*T)
    (coarse : 2*u ≤ (G+1)*a)
    (split : j*(k*G*a) ≤ k*G*a + 4*H)
    (before : old ≤ H + 2*k*G*u*j) (after : young ≤ B*H)
    (source : out ≤ 4*(old+young)) :
    out ≤ 176*k*G*T := by
  have edge := boundary pos b bg speed dur rg coarse split
  have amp : B ≤ k*G := bg.trans (by simpa using Nat.mul_le_mul_right G speed)
  have short := Nat.mul_le_mul (show B+1 ≤ 2*(k*G) by omega) rg
  linarith only [edge,short,before,after,source]

theorem window_cost (b : 1 ≤ B) (bg : B ≤ G) (speed : 1 ≤ k)
    (w : Witness B k G T n) : n ≤ 480*k*G*T := by
  have m := intermediate b bg speed w.duration w.range w.edge w.groups
  have f := terminal w.nonempty b bg speed w.duration w.range w.coarse w.split
    w.disjoint w.distinct w.paid
  linarith only [w.directions,m,f]

theorem on_time {J : Type} {s : Finset J} {start due done : J → ℕ} {endTime : ℕ}
    (b : 1 ≤ B) (bg : B ≤ G) (speed : 1 ≤ k)
    (length : ∀ i ∈ s, start i < due i)
    (priority : Priority s start due done (480*k*G) endTime)
    (evidence : ∀ l r, l < r → r ≤ endTime → (window s start due l r).Nonempty →
      Nonempty (Witness B k G (r-l) (window s start due l r).card)) :
    ∀ i ∈ s, due i ≤ endTime → done i < due i := by
  apply edf length priority
  intro l r lt h
  by_cases existsJob : (window s start due l r).Nonempty
  · obtain ⟨w⟩ := evidence l r lt h existsJob
    exact window_cost b bg speed w
  · rw [not_nonempty_iff_eq_empty.mp existsJob,card_empty]
    exact Nat.zero_le _

theorem earlier_child {time childTime q p : ℕ} (order : childTime ≤ time)
    (rank : p * 2 ≤ q) : childTime + 2*p ≤ time + q := by omega

theorem following {P x Y : ℕ} (b : 1 ≤ B)
    (edge : P ≤ (B+2)*x) (full : B*k*x ≤ Y) :
    k*P ≤ 3*Y := by
  have h := Nat.mul_le_mul_left k edge
  have d := Nat.mul_le_mul_right (k*x) (show B+2 ≤ 3*B by omega)
  linarith only [h,d,full]

#print axioms intermediate
#print axioms boundary
#print axioms terminal
#print axioms window_cost
#print axioms on_time
#print axioms earlier_child
#print axioms following
end Ticket.Staged
