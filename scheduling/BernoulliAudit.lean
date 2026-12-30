import Std

/-! Finite rational traces. All scalar costs, times, rebates and expectations
    use common-denominator ticks. Probability identities use natural-number
    numerators; no floating-point conversion occurs. -/
namespace BernoulliAudit

/-- The physical source contributes its entire mass with conditional
probability a/b. Cross products avoid a field or division convention. -/
theorem split_cost (a b m : Nat) (p : a ≤ b) :
    a*m + (b-a)*0 = a*m ∧ a*m + (b-a)*m = b*m := by
  constructor
  · simp
  · rw [← Nat.add_mul]
    congr 1
    omega

/-- A surviving original owner has occupancy bounded by its residual
fraction. Independent thinning retains this direction of the inequality. -/
theorem thin (p r a b : Nat) (bound : p ≤ r) (cut : a ≤ b) :
    (b-a)*p + a*r ≤ b*r := by
  have step := Nat.mul_le_mul_left (b-a) bound
  have eq : (b-a)*r+a*r=b*r := by
    rw [← Nat.add_mul,Nat.sub_add_cancel cut]
  omega

/-- If a fraction t/d leaves the original owner at u, the integral
of the released occupancy on [u,e) is scaled by precisely that fraction. -/
theorem released (w t d s u e : Nat) (part : w+t=d)
    (born : s ≤ u) (early : u ≤ e) :
    d*(u-s)+w*(e-u)+t*(e-u) = d*(e-s) := by
  rw [Nat.add_assoc,← Nat.add_mul,part,← Nat.mul_add]
  congr 1
  omega

/-- Piecewise loss partition. Before the first prepack the uncollected
amount is bounded by the write discount. Afterwards, by residual time.
All terms below use the same proportional unit. -/
theorem first_discount (nominal current receipt before after residual : Nat)
    (deficit : receipt + before + after = nominal)
    (prior : before + current ≤ nominal)
    (later : after ≤ residual) :
    nominal + current ≤ receipt + nominal + residual := by omega

structure Charge where
  target : Nat
  receipt : Nat
  saving : Nat
  discount : Nat
  direct : Nat

def Covered (c : Charge) : Prop :=
  c.target ≤ c.receipt+c.saving+c.discount+c.direct

def total (xs : List Charge) (f : Charge → Nat) := (xs.map f).sum

theorem sum_loss (xs : List Charge) (covered : ∀ c ∈ xs, Covered c) :
    total xs Charge.target ≤ total xs Charge.receipt+total xs Charge.saving+
      total xs Charge.discount+total xs Charge.direct := by
  induction xs with
  | nil => simp [total]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp covered
    have agg := ih tail
    unfold Covered at head
    simp only [total,List.map_cons,List.sum_cons] at agg ⊢
    omega

variable {H N L B₀ V E U S G J Vd Nd V₀ F K K' T P R B cost : Nat}

/-- C is the sum of the receipts of released portions only. -/
theorem missing {C : Nat} (receipt : B₀ + C = H + E)
    (loss : C + U = N) : U+H+E=B₀+N := by omega

theorem zero_slack (archive : J+Vd ≤ F)
    (direct : Nd + V ≤ N + Vd)
    (waits : V ≤ N) : J+Nd+2*V ≤ F+2*N := by omega

theorem physical {read write transition : Nat}
    (own : read+V₀+P ≤ H+V+T+transition+G+J)
    (transient : transition ≤ V₀)
    (born : write ≤ B₀+K')
    (costed : cost = read+write) :
    cost+P ≤ B₀+K'+H+V+T+J+G := by omega

theorem cost_bound
    (life : L+N=H)
    (waits : V ≤ N)
    (deficit : U+H+E=B₀+N)
    (reading : J+Vd ≤ F)
    (direct : Nd+V ≤ N+Vd)
    (missingPaid : U+K' ≤ P+K+Nd)
    (packing : K+T+F = H+V)
    (physicalCost : cost + P ≤ B₀+K'+H+V+T+J+G) :
    cost+L ≤ 4*H+E+G := by omega

theorem ratio (bound : cost+L ≤ 4*H+E+G)
    (activation : H+E ≤ B₀+S)
    (comparison : B₀+S+G ≤ B+R) :
    cost+L+3*E+3*G ≤ 4*(B+R) := by omega

#print axioms split_cost
#print axioms thin
#print axioms released
#print axioms first_discount
#print axioms sum_loss
#print axioms missing
#print axioms zero_slack
#print axioms physical
#print axioms cost_bound
#print axioms ratio

end BernoulliAudit
