import BatchStream

/-! The deposit occurs exactly once in each budget. Pair it with the
rounding cost of the first file, preserving both the output-only bound
and the cheaper bound for writes alone. -/
namespace Ticket.Threshold.Packing
open Machine Machine.Raw Machine.Whole.Count Continuum Dyadic Balanced Changing
noncomputable section

variable {xs : List IDs} {p : Fees} {obs : Answers} {j : Nat}
  {cmp : List Path.Frame}

theorem budget (u : valid xs) (nn : Nonnegative xs p) (fall : Continuum.Falling xs p)
    (ok : Close xs p obs) (cover : Raw.Covers xs cmp) :
    let out := meter xs obs
    W none p out + (Path.reads out : ℝ) ≤ mass xs p 0 xs.length + 3*Continuum.cost none p cmp ∧
    W none p out ≤ mass xs p 0 xs.length + 2*Continuum.cost none p cmp := by
  let q := den xs xs.length
  let a := dynamic xs (posted xs obs) (posted_fall xs obs)
  let d := dynamic xs (approx q p) (approx_falling fall q)
  have nz : 0<q := den_pos _ _
  have pos : 0<(q:ℝ) := Nat.cast_pos.mpr nz
  obtain ⟨both,write⟩ := deposit_grid nz u (active xs obs) (posted_fall xs obs)
    (approx_falling fall q) (fun _ hi _ hx => (Dyadic.compare fall ok hi hx).2)
    (room xs q) cover
  have start := paid (i:=0) (n:=xs.length) u nz nn fall (by simp)
  rw [Nat.zero_mul] at start
  have good := meter_covers u obs
  have prot := protection fall ok none good
  change (q:ℝ)*Continuum.cost none p (meter xs obs) ≤
    (units none a.price q (meter xs obs) : ℝ) at prot
  rw [additive] at prot
  have v := (fixed_original (weight:=fun _ => 0)).mpr good
  have unit := upper_build fall ok none rfl [] (by rw [Nat.zero_add,good.1]) v.2
  change (q:ℝ)*buildFrom none p 0 [] (meter xs obs) ≤
    ((buildFrom none a.price 0 [] (meter xs obs) : Nat) : ℝ) at unit
  rw [additive_from] at unit
  have last := (Balanced.gap none nn q cover).1
  change ((buildFrom none d.price 0 [] cmp : Nat) : ℝ) ≤ _ at last
  rw [additive_from] at last
  unfold W at last
  have bound : (Raw.score d q cmp : ℝ) ≤ (q:ℝ)*Continuum.cost none p cmp := by
    unfold Raw.score Continuum.cost Path.build
    push_cast
    linarith only [last]
  have first := (Nat.cast_le (α:=ℝ)).mpr both
  have second := (Nat.cast_le (α:=ℝ)).mpr write
  rw [Nat.cast_add,Nat.cast_mul] at first second
  change (Raw.score a q (meter xs obs) : ℝ) ≤
    (deposits xs (approx q p) (approx_falling fall q) q nz : ℝ) + (↑(3:Nat):ℝ)*↑(Raw.score d q cmp) at first
  change (Path.build a (meter xs obs) : ℝ) ≤
    (deposits xs (approx q p) (approx_falling fall q) q nz : ℝ) + (↑(2:Nat):ℝ)*↑(Raw.score d q cmp) at second
  change (deposits xs (approx q p) (approx_falling fall q) q nz : ℝ) ≤
    (q:ℝ)*mass xs p 0 xs.length at start
  norm_num only [Nat.cast_ofNat] at first second
  constructor
  · change Continuum.cost none p (meter xs obs) ≤ _
    apply le_of_mul_le_mul_left _ pos
    linarith only [prot,first,bound,start]
  · change W none p (meter xs obs) ≤ _
    unfold W
    apply le_of_mul_le_mul_left _ pos
    unfold Path.build at second
    linarith only [unit,second,bound,start]

theorem rounded_cost (hj : j ≤ 1) (u : valid xs) (nn : Nonnegative xs p)
    (fall : Continuum.Falling xs p) (ok : Close xs p obs) (cover : Raw.Covers xs cmp) :
    let out := meter xs obs
    let b := Latest.minimum j
    Blocks.cost b none p out ≤ 4*Blocks.cost b none p cmp ∧
    Blocks.writesFrom b none p 0 [] out ≤ 3*Blocks.cost b none p cmp := by
  have good := meter_covers u obs
  have r := (certified u obs).steps
  have nd : ∀ c ∈ meter xs obs, c.flatten.Nodup := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (r.partition u hi).1
  have v := (fixed_original (weight:=fun _ => 0)).mpr good
  have c := (fixed_original (weight:=fun _ => 0)).mpr cover
  have pad := charge_from u nn hj rfl r (i:=0) rfl nd (good.1.symm.trans cover.1)
    (P:=[]) (by simp) v.2 c.2
  rw [← good.1,List.length_nil,Nat.cast_zero,add_zero] at pad
  have low := (Blocks.sandwich (admissible hj) nn none cover).1
  have many := (Nat.cast_le (α:=ℝ)).mpr (comparison cover)
  obtain ⟨both,one⟩ := budget u nn fall ok cover
  dsimp only
  unfold W at both one
  unfold Blocks.cost at low ⊢
  rw [Nat.cast_add] at low
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [pad,both,many,low]
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [pad,one,many,low]

theorem seven (hj : j ≤ 1) (u : valid xs) (nn : Nonnegative xs p)
    (fall : Continuum.Falling xs p) (ok : Close xs p obs) (cover : Raw.Covers xs cmp) :
    let out := meter xs obs
    let b := Latest.minimum j
    2*Blocks.writesFrom b none p 0 [] out + Path.reads out ≤ 7*Blocks.cost b none p cmp := by
  obtain ⟨a,b⟩ := rounded_cost hj u nn fall ok cover
  unfold Blocks.cost at a
  dsimp only
  unfold Blocks.cost at b ⊢
  omega

#print axioms budget
#print axioms rounded_cost
#print axioms seven
end
end Ticket.Threshold.Packing
