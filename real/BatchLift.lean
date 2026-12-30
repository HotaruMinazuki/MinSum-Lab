import BatchBound

/-! Transfer rounded bills file by file, before summing. An arbitrary
tariff on total payload is allowed in this transfer. -/
namespace Ticket.Threshold.Packing
open Machine Machine.Raw Machine.Retirement Continuum Dyadic LSM
noncomputable section
variable {k : Schema} {xs : List IDs} {p : Fees} {i : Nat}
  {s : Path.Input} {f : IDs} {cs : List Path.Frame}

theorem identical (k : Schema) (b : ℝ → Nat) (p : Fees) (sub : f ⊆ arrived xs i) :
    tariff b (some k) (Resident.price k xs p) i f =
      tariff b none (Resident.price k xs p) i f := by
  unfold tariff
  apply congrArg b
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (if Fresh k f x then Resident.price k xs p i x else 0) = Resident.price k xs p i x
  by_cases live : Fresh k (arrived xs i) x
  · simp [earlier sub live]
  · simp [Resident.price,live]

theorem identical_path (k : Schema) (b : ℝ → Nat) (p : Fees)
    (born : s.born = birth xs) (prev : Path.Frame)
    (stop : i+cs.length ≤ xs.length) (good : Path.OriginalFrom s i cs) :
    Blocks.writesFrom b (some k) (Resident.price k xs p) i prev cs =
      Blocks.writesFrom b none (Resident.price k xs p) i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := good
    rw [Blocks.writesFrom,Blocks.writesFrom,ih c (by omega) tail]
    apply congrArg (· + _)
    apply congrArg List.sum
    exact List.map_congr_left (fun f hf => identical k b p
      (subset_frame born (by omega) head f (Path.mem_new.mp hf).1))

theorem frozen_bill (b : ℝ → Nat) (p : Fees) (ord : LSM.Ordered k xs)
    (u : valid xs) (nd : f.Nodup) (sub : f ⊆ arrived xs i) :
    tariff b (some k) (Resident.price k xs p) i (frozen k (arrived xs i) f) =
      tariff b none (Resident.price k xs p) i f := by
  rw [← identical k b p sub]
  have both := Descriptor.frozen_rows ord (arrived_sub xs i) sub
  have perm : (Surface.payload k (frozen k (arrived xs i) f)).Perm (Descriptor.heads k (arrived xs i) f) := Descriptor.perm_of_same
    (List.Pairwise.filter _ (List.Pairwise.filter _ (arrived_nd u i)))
    (List.Pairwise.filter _ nd) both
  unfold tariff
  rw [Latest.payload_sum,Resident.global_sum k p sub, (perm.map (Resident.price k xs p i)).sum_eq]
  apply congrArg b
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  exact if_pos (Descriptor.mem_heads.mp hx).2

theorem freeze_path (b : ℝ → Nat) (p : Fees) (ord : LSM.Ordered k xs) (u : valid xs)
    (born : s.born = birth xs) (r : List LSM.Slot)
    (stop : i+cs.length ≤ xs.length) (good : Path.OriginalFrom s i cs) :
    writesFrom (tariff b (some k) (Resident.price k xs p)) i (display r)
      (projectFrom k xs i r cs) ≤
    writesFrom (tariff b none (Resident.price k xs p)) i (virtual r) cs := by
  induction cs generalizing i r with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := good
    have later := ih (evolve k (arrived xs i) r c) (by omega) tail
    rw [shadow_eq] at later
    rw [projectFrom,writesFrom,writesFrom]
    apply Nat.add_le_add _ later
    let realFiles := display (evolve k (arrived xs i) r c)
    let changed := Path.New (virtual r) c
    let fee := tariff b (some k) (Resident.price k xs p) i
    have uq : Path.Unique realFiles := clean_unique _
    have nd : realFiles.Nodup := List.Pairwise.imp
      (S := fun a b => a ≠ b) (fun {a b} h eq => h (by subst b; exact Path.Same.refl a)) uq
    calc
      _ ≤ total fee (changed.map (frozen k (arrived xs i))) := by
        apply support (List.Pairwise.filter _ nd)
        exact fun _ h _ => ⟨display_new h,Nat.le_refl _⟩
      _ = total (fun f => fee (frozen k (arrived xs i) f)) changed := by
        simp only [total,List.map_map,Function.comp_def]
      _ ≤ _ := by
        apply total_mono
        intro f hf
        have mem := (Path.mem_new.mp hf).1
        exact Nat.le_of_eq (frozen_bill b p ord u (head.2.1 f mem)
          (subset_frame born (by omega) head f mem))

#print axioms identical_path
#print axioms freeze_path
end
end Ticket.Threshold.Packing
