import Scale

/-! Arbitrary denominators. The hypotheses compare only prices actually
observed up to the common prefix, by integer cross multiplication. -/
namespace Ticket.Machine

theorem online_reindex {q r : Nat} (pos : 0 < q) (up : 0 < r) (same : q = r)
    (p : Path.Input) (ins : Nat → IDs) :
    online p ins q pos = online p ins r up := by
  subst r
  rfl

theorem rational_causal {p r : Path.Input} {xs ys : Nat → IDs} {q d n : Nat}
    (pos : 0 < q) (up : 0 < d) (left : Batches p xs) (right : Batches r ys)
    (lh : n ≤ p.steps) (rh : n ≤ r.steps)
    (seen : ∀ i, i < n → xs i = ys i ∧
      ∀ x, p.born x ≤ i → p.price i x*d = r.price i x*q) :
    (online p xs q pos).take n = (online r ys d up).take n := by
  rw [← online_scale pos up left,← online_scale up pos right,
      online_reindex (Nat.mul_pos up pos) (Nat.mul_pos pos up) (Nat.mul_comm d q)]
  exact endpoint_visible (Nat.mul_pos pos up) left lh rh seen

theorem Raw.rational_endpoint {xs ys : List IDs} {p r : Nat → Nat → Nat}
    {left : Raw.Falling xs p} {right : Raw.Falling ys r} {q d n : Nat}
    (pos : 0 < q) (up : 0 < d) (first : Raw.valid xs) (second : Raw.valid ys)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ Raw.arrived xs i, p i x*d = r i x*q) :
    (online (Raw.dynamic xs p left) (Raw.get xs) q pos).take n =
    (online (Raw.dynamic ys r right) (Raw.get ys) d up).take n :=
  rational_causal pos up (Raw.dynamic_batches first) (Raw.dynamic_batches second) lh rh
    (fun i hi => ⟨Raw.get_prefix same i hi,fun x hx =>
      seen i hi x ((Raw.in_universe (Nat.lt_of_lt_of_le hi lh)).mpr hx)⟩)


#print axioms rational_causal
#print axioms Raw.rational_endpoint
end Ticket.Machine

