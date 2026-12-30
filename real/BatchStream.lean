import BatchPad

namespace Ticket.Threshold.Packing
open Machine Machine.Raw Machine.Whole Machine.Whole.Count Continuum Dyadic Changing
noncomputable section

def mass (xs : List IDs) (p : Fees) (i : Nat) : Nat → ℝ
  | 0 => 0
  | n+1 => volume (p i) (Raw.get xs i) + mass xs p (i+1) n

variable {xs : List IDs} {p : Fees} {j q i : Nat}

theorem born_now (u : valid xs) (hi : i < xs.length) :
    Raw.get xs i ⊆ arrived xs i :=
  fun x hx => (in_universe hi).mpr (Nat.le_of_eq ((at_birth u hi x).mp hx))

theorem paid {n : Nat} (u : valid xs) (nz : 0<q) (nn : Nonnegative xs p)
    (fall : Continuum.Falling xs p) (stop : i+n ≤ xs.length) :
    let d := dynamic xs (approx q p) (approx_falling fall q)
    (placed (d.grid q nz) (expand q (Raw.get xs)) (i*q) (n*q) : ℝ) ≤
      (q : ℝ)*mass xs p i n := by
  induction n generalizing i with
  | zero => simp [mass,placed]
  | succ n ih =>
    have hi : i < xs.length := by omega
    have here := (file_gap none p i (Raw.get xs i) q
      (fun x hx => nn i hi x (born_now u hi hx))).1
    dsimp only
    rw [mass,block,Nat.cast_add,mul_add]
    apply add_le_add _ (ih (i:=i+1) (by omega))
    exact here

theorem flat (w : Nat → ℝ) (C : Path.Frame) :
    volume w C.flatten = (C.map (volume w)).sum := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    unfold volume at *
    rw [List.flatten_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem charge_from {s : Path.Input} (u : valid xs) (nn : Nonnegative xs p)
    (hj : j ≤ 1) (born : s.born = birth xs)
    {A P : Path.Frame} {tail : List IDs} {out cmp : List Path.Frame}
    (r : Runs A tail out) (off : xs.drop i = tail)
    (nd : ∀ c ∈ out, c.flatten.Nodup) (len : out.length=cmp.length)
    (old : ∀ f ∈ P, ∀ x ∈ f, s.born x < i)
    (good : Path.OriginalFrom s i out) (cover : Path.OriginalFrom s i cmp) :
    (Blocks.writesFrom (Latest.minimum j) none p i A out : ℝ) + mass xs p i out.length ≤
      buildFrom none p i A out + A.length + (batches tail : ℝ) +
      (Blocks.writesFrom (Latest.minimum j) none p i P cmp : ℝ) := by
  induction r generalizing i P cmp with
  | nil =>
    cases cmp <;> simp_all only [List.length_cons,List.length_nil,Nat.zero_ne_add_one]
    simp [Blocks.writesFrom,mass,buildFrom,batches]
  | @cons A B b rest out first more ih =>
    cases cmp with
    | nil => simp at len
    | cons c cmp =>
      have hi : i<xs.length := by
        have l := congrArg List.length off
        rw [List.length_drop,List.length_cons] at l
        omega
      rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at off
      have be : b = Raw.get xs i := by rw [Raw.get,List.getElem?_eq_getElem hi,← off.1]; rfl
      subst b
      obtain ⟨oh,ot⟩ := good
      obtain ⟨ch,ct⟩ := cover
      obtain ⟨unique,left⟩ := List.forall_mem_cons.mp nd
      have next : ∀ f ∈ c, ∀ x ∈ f, s.born x < i+1 :=
        fun f hf x hx => Nat.lt_succ_of_le ((ch.2.2 x).mpr ⟨f,hf,hx⟩)
      have later := ih off.2 left (by simpa using len) next ot ct
      have sub : Raw.get xs i ⊆ (Path.New P c).flatten := by
        intro x hx
        have now : s.born x = i := by rw [born]; exact (at_birth u hi x).mp hx
        obtain ⟨f,hf,h⟩ := (ch.2.2 x).mp now.le
        refine List.mem_flatten.mpr ⟨f,Path.mem_new.mpr ⟨hf,?_⟩,h⟩
        rintro ⟨g,hg,same⟩
        exact (Nat.ne_of_lt (old g hg x (same.1 x h))) now
      have pos : ∀ x ∈ (Path.New P c).flatten, 0 ≤ p i x := by
        intro x hx
        obtain ⟨f,hf,m⟩ := List.mem_flatten.mp hx
        exact nn i hi x (LSM.subset_frame born hi ch f (Path.mem_new.mp hf).1 m)
      have lower := Latest.less_volume (get_nodup u i) sub pos
      change volume (p i) _ ≤ volume (p i) (Path.New P c).flatten at lower
      rw [flat] at lower
      have now := local_bill hj first unique (get_nodup u i) (w:=p i)
        (fun f hf => Blocks.sum_nonneg (fun x hx =>
          nn i hi x (LSM.subset_frame born hi oh f (Path.mem_new.mp hf).1 hx)))
        lower (fun f hf => Blocks.sum_nonneg (fun x hx => pos x
          (List.mem_flatten.mpr ⟨f,hf,hx⟩))) (by
            intro ne no
            obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
            have bad := sub hx
            simp [no] at bad)
      rw [Blocks.writesFrom,Blocks.writesFrom,buildFrom,List.length_cons,mass,batches,
        Nat.cast_add,Nat.cast_add,Nat.cast_add]
      have eq (f : IDs) : Continuum.bill none p i f = p i := rfl
      have value : volume (p i) = fun f => (f.map (p i)).sum := rfl
      simp only [pages,value,eq] at now ⊢
      linarith only [now,later]

#print axioms paid
#print axioms charge_from
end
end Ticket.Threshold.Packing
