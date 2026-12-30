import TrimVisible

namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def physical (k : LSM.Schema) (xs : List IDs) (w : Nat → Nat → Nat) (q : Nat) :=
  LSM.project k xs (compute xs (LSM.down k xs w) q)

variable {k l : LSM.Schema} {xs ys : List IDs} {w v : Nat → Nat → Nat} {n q : Nat}

theorem projected (nz : 0<q) (ord : LSM.Ordered k xs) (u : valid xs) (fall : Falling xs w) :
    let out := physical k xs w q
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      LSM.score k w q out ≤
        4 * (LSM.buildFrom k w 0 [] cmp + entries 0 [] cmp) + 3 * (Path.reads cmp*q) ∧
      LSM.buildFrom k w 0 [] out ≤
        3 * (LSM.buildFrom k w 0 [] cmp + entries 0 [] cmp) + 2 * (Path.reads cmp*q) := by
  obtain ⟨ok,all⟩ := comparison nz u (LSM.dropping k fall)
  obtain ⟨good,write,read⟩ := LSM.projection ord u fall ok
  refine ⟨good,?_⟩
  intro cmp covers
  have lo := LSM.comparison (k:=k) fall covers
  have fee := Nat.mul_le_mul_right q read
  have a := all cmp covers
  unfold score at a
  unfold LSM.score physical
  constructor <;> omega

theorem projected_causal (nz : 0<q) (u : valid xs) (fall : Falling xs w)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length) (same : xs.take n = ys.take n)
    (keys : ∀ i, i<n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, w i x=v i x) :
    (physical k xs w q).take n = (physical l ys v q).take n := by
  have good := (comparison nz u (LSM.dropping k fall)).1
  have source := (dynamic_original (fall:=LSM.dropping k fall)).mpr good
  apply LSM.projection_causal rfl source.2 same keys lh (by omega)
  apply causal nz lh rh same
  intro i hi x hx
  unfold LSM.down LSM.charge
  simp only [← LSM.arrived_eq same hi,LSM.fresh_eq (keys i hi) hx,seen i hi x hx]

#print axioms projected
#print axioms projected_causal
end Ticket.Threshold.Changing
