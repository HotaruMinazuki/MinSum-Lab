import LSM
import Accelerated

/-! LSM input with individually chosen rational prices.
The controller raises its resolution on demand without replaying the past. -/
namespace Ticket.LSM.Stream
open Machine Machine.Raw Machine.Raw.Fractional

def virtualPrice (k : Schema) (xs : List IDs) (p : Tape) (i x : Nat) : Fee :=
  if Fresh k (arrived xs i) x then p i x else {p i x with num := 0}

theorem fall_virtual {k : Schema} {xs : List IDs} {p : Tape}
    (fall : Decreasing xs p) : Decreasing xs (virtualPrice k xs p) := by
  intro x i j born le inside
  unfold virtualPrice
  by_cases live : Fresh k (arrived xs j) x
  · rw [if_pos live,if_pos (earlier (LSM.grow le) live)]
    exact fall born le inside
  · simp [live]

theorem compatible {k : Schema} {xs : List IDs} {p : Tape} {q : Nat}
    (ok : Compatible xs p q) : Compatible xs (virtualPrice k xs p) q := by
  intro i hi x hx
  unfold virtualPrice
  split <;> exact ok i hi x hx

theorem numeric (k : Schema) (xs : List IDs) (p : Tape) (q : Nat) :
    numerator (virtualPrice k xs p) q = down k xs (numerator p q) := by
  funext i x
  unfold numerator down charge virtualPrice
  split <;> simp [numerator,Fee.units]

def schedule (k : Schema) (xs : List IDs) (p : Tape) :=
  project k xs (accelerated xs (virtualPrice k xs p))

theorem agrees {k : Schema} {xs : List IDs} {p : Tape} {q : Nat}
    (pos : 0 < q) (u : valid xs) (fall : Decreasing xs p) (ok : Compatible xs p q) :
    schedule k xs p = algorithm k xs (numerator p q) (fall_units fall ok) q pos := by
  rw [schedule,accelerated_eq,onlineFees_eq u (fall_virtual fall),
    stream_eq pos u (fall_virtual fall) (compatible ok)]
  unfold compute algorithm plan Raw.schedule online ticks
  simp only [Path.Input.grid,dynamic,numeric]

theorem five_at {k : Schema} {xs : List IDs} {p : Tape} {q : Nat}
    (pos : 0 < q) (u : valid xs) (ord : Ordered k xs) (fall : Decreasing xs p)
    (ok : Compatible xs p q) :
    Raw.Covers xs (schedule k xs p) ∧ ∀ cmp, Raw.Covers xs cmp →
      LSM.score k (numerator p q) q (schedule k xs p) ≤
      5 * LSM.score k (numerator p q) q cmp := by
  rw [agrees pos u fall ok]
  exact LSM.five _ _ _ _ _ _ u ord

theorem five {k : Schema} {xs : List IDs} {p : Tape}
    (u : valid xs) (ord : Ordered k xs) (fall : Decreasing xs p) :
    let q := resolution xs p
    Raw.Covers xs (schedule k xs p) ∧ ∀ cmp, Raw.Covers xs cmp →
      LSM.score k (numerator p q) q (schedule k xs p) ≤
      5 * LSM.score k (numerator p q) q cmp :=
  five_at (resolution_pos _ _) u ord fall (resolution_ok _ _)

theorem causal {k l : Schema} {xs ys : List IDs} {p r : Tape} {n : Nat}
    (u : valid xs) (v : valid ys) (left : Decreasing xs p) (right : Decreasing ys r)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length) (same : xs.take n = ys.take n)
    (keys : ∀ i, i < n → Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i,
      (p i x).num * (r i x).den = (r i x).num * (p i x).den) :
    (schedule k xs p).take n = (schedule l ys r).take n := by
  rw [agrees (resolution_pos xs p) u left (resolution_ok _ _),
      agrees (resolution_pos ys r) v right (resolution_ok _ _)]
  apply LSM.causal _ _ u v lh rh same keys
  intro i hi x hx
  exact Fee.same (resolution_ok xs p i (by omega) x hx)
    (resolution_ok ys r i (by omega) x (by rw [← arrived_eq same hi]; exact hx)) (seen i hi x hx)

#print axioms Ticket.LSM.Stream.five
#print axioms Ticket.LSM.Stream.causal
end Ticket.LSM.Stream
