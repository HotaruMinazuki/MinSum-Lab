import Jump

/-! Event-driven front end to the incremental rational controller. -/
namespace Ticket.Machine.Raw.Fractional
open Scale

def fastUpdate (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) : Live :=
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map fees))
  let bs := c.pools.map (bank (d/c.grid))
  ⟨ids,d,Jump.segment (fun x => (fees x).units d) (i*d) fresh bs d⟩

def fastConsume (p : Tape) (i : Nat) (c : Live) : List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let next := fastUpdate c i fresh (p i)
    cover next.pools :: fastConsume p (i+1) next xs

def accelerated (xs : List IDs) (p : Tape) := fastConsume p 0 empty xs

theorem fastUpdate_eq (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :
    fastUpdate c i fresh fees = update c i fresh fees := by
  simp only [fastUpdate,update,stepBanks,Jump.segment_eq]

theorem fastConsume_eq (p : Tape) (i : Nat) (c : Live) (xs : List IDs) :
    fastConsume p i c xs = consume p i c xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons x xs ih => rw [fastConsume,consume,fastUpdate_eq,ih]

theorem accelerated_eq (xs : List IDs) (p : Tape) :
    accelerated xs p = onlineFees xs p := fastConsume_eq p _ _ xs

theorem accelerated_at {xs : List IDs} {p : Tape} {q : Nat}
    (pos : 0 < q) (unique : valid xs) (fall : Decreasing xs p) (ok : Compatible xs p q) :
    Competitive xs (dynamic xs (numerator p q) (fall_units fall ok)) q (accelerated xs p) := by
  rw [accelerated_eq,onlineFees_eq unique fall]
  exact five_at pos unique fall ok

theorem accelerated_five {xs : List IDs} {p : Tape}
    (unique : valid xs) (fall : Decreasing xs p) :
    Competitive xs (dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (accelerated xs p) := by
  rw [accelerated_eq]
  exact onlineFees_five unique fall

theorem accelerated_causal {xs ys : List IDs} {p r : Tape} {n : Nat}
    (first : valid xs) (second : valid ys) (left : Decreasing xs p) (right : Decreasing ys r)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i,
      (p i x).num * (r i x).den = (r i x).num * (p i x).den) :
    (accelerated xs p).take n = (accelerated ys r).take n := by
  rw [accelerated_eq,accelerated_eq]
  exact onlineFees_causal first second left right lh rh same seen

#print axioms fastUpdate_eq
#print axioms accelerated_eq
#print axioms accelerated_at
#print axioms accelerated_five
#print axioms accelerated_causal
end Ticket.Machine.Raw.Fractional

