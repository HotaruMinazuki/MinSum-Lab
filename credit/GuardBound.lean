import GuardSweep

/-! Whole-file deletion conserves live coverage, exposes an exact loss
of nominal funds, and bounds post-sweep metadata by current key count. -/
namespace Ticket.Machine.Guard

theorem silent {live : Active} {gone : List Chunk}
    (dead : ∀ f ∈ gone, visible live f = false) :
    ∀ x ∈ contents gone, live x = false := by
  intro x hx
  obtain ⟨f,hf,xf⟩ := List.mem_flatMap.mp hx
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (dead _ hf) _ xf)

theorem empty_filter {α : Type} {p : α → Bool} {l : List α}
    (no : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨here,yes⟩ := List.mem_filter.mp hx
  exact Bool.false_ne_true ((no _ here).symm.trans yes)

theorem Removal.visible_files {live : Active} {a b : List Chunk} (ok : Removal live a b) :
    (b.filter (visible live)).Perm (a.filter (visible live)) := by
  obtain ⟨_,eq,dead⟩ := ok.deleted
  have same := eq.filter (visible live)
  rw [List.filter_append,empty_filter dead,List.append_nil] at same
  exact same

theorem Removal.rows {live : Active} {a b : List Chunk} (ok : Removal live a b) :
    ((contents b).filter live).Perm ((contents a).filter live) := by
  obtain ⟨gone,eq,dead⟩ := ok.deleted
  have same : (contents (b ++ gone)).Perm (contents a) := eq.flatMap_right _
  rw [contents_add] at same
  have rows := same.filter live
  rw [List.filter_append,empty_filter (silent dead),List.append_nil] at rows
  exact rows

theorem Removal.nd {live : Active} {a b : List Chunk} (ok : Removal live a b)
    (prior : (contents a).Nodup) : (contents b).Nodup := by
  obtain ⟨gone,eq,_⟩ := ok.deleted
  have same : (contents (b ++ gone)).Perm (contents a) := eq.flatMap_right _
  rw [contents_add] at same
  exact (List.pairwise_append.mp (same.nodup_iff.mpr prior)).1

theorem Removal.funds {live : Active} {a b : List Chunk} (ok : Removal live a b)
    (t : Nat) (p : Nat → Nat) (free : ∀ x, live x = false → p x = 0) :
    ∃ gone, (b ++ gone).Perm a ∧ mass a = mass b + mass gone ∧
      debt t a = debt t b + debt t gone ∧ total p (contents a) = total p (contents b) := by
  obtain ⟨gone,eq,dead⟩ := ok.deleted
  refine ⟨gone,eq,?_,?_,?_⟩
  · rw [mass,← total_perm Chunk.mass eq,total_join]
  · rw [debt,← total_perm (gap t) eq,total_join]
  · have same : (contents (b ++ gone)).Perm (contents a) := eq.flatMap_right _
    have lost : total p (contents gone) = 0 := Path.sum_zero _ _ (fun x hx => free x (silent dead x hx))
    rw [← total_perm p same,contents_add,total_join,lost,Nat.add_zero]

theorem enough (live : Active) (fs : List Chunk) :
    (fs.filter (visible live)).length ≤ ((contents fs).filter live).length := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    rw [contents_cons,List.filter_append,List.length_append,List.filter_cons]
    split
    · rename_i present
      have pos := List.length_filter_pos_iff.mpr (List.any_eq_true.mp present)
      rw [List.length_cons]
      omega
    · omega

theorem outer_size (live : Active) (b : Bank) :
    (thin live b).rest.length ≤ ((thin live b).rest.filter (visible live)).length + 1 := by
  simp only [thin]
  cases candidates b with
  | nil => simp [List.filter_filter]
  | cons g gs =>
    simp only [List.length_cons,List.filter_cons,List.filter_filter,Bool.and_self]
    split <;> simp

theorem counts (live : Active) (b : Bank) :
    (files (part live b)).length ≤ 3*(b.files.filter (visible live)).length ∧
    (part live b).length ≤ (b.files.filter (visible live)).length := by
  by_cases alive : occupied live b = true
  · have pos : 0 < (b.files.filter (visible live)).length :=
      List.length_filter_pos_iff.mpr (List.any_eq_true.mp alive)
    have same := (kept live b).visible_files.length_eq
    have extra := outer_size live b
    rw [part,if_pos alive]
    simp only [files_cons,files_nil,List.append_nil,List.length_cons,List.length_nil]
    have tails : ((thin live b).rest.filter (visible live)).length ≤
        (b.files.filter (visible live)).length := by
      rw [← same,Bank.files,List.filter_cons]
      split <;> simp
    omega
  · simp [part,alive]

theorem size (live : Active) (bs : List Bank) :
    (files (sweep live bs)).length ≤ 3*((files bs).filter (visible live)).length ∧
    (sweep live bs).length ≤ ((files bs).filter (visible live)).length := by
  induction bs with
  | nil => simp [sweep]
  | cons b bs ih =>
    obtain ⟨filesB,banksB⟩ := counts live b
    change (files (part live b ++ sweep live bs)).length ≤
        3*((b.files ++ files bs).filter (visible live)).length ∧
      (part live b ++ sweep live bs).length ≤ ((b.files ++ files bs).filter (visible live)).length
    rw [files_add,List.length_append,List.filter_append,List.length_append,List.length_append]
    omega

theorem one (u : IDs) : total (fun _ => 1) u = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => rw [total_cons,ih,List.length_cons,Nat.add_comm]

theorem count_le {u v : IDs} (nd : u.Nodup) (sub : u ⊆ v) : u.length ≤ v.length := by
  rw [← one,← one v]
  exact LSM.support nd (fun _ h _ => ⟨sub h,Nat.le_refl _⟩)

/-- The metadata bound does not require old IDs to be present. Dead
IDs may have already been removed from existing descriptors. -/
theorem bound {live : Active} {bs : List Bank} {heads : IDs}
    (nd : (contents (files bs)).Nodup)
    (covers : ∀ x ∈ contents (files bs), live x = true → x ∈ heads) :
    (files (sweep live bs)).length ≤ 3*heads.length ∧
    (sweep live bs).length ≤ heads.length ∧
    ((contents (files (sweep live bs))).filter live).length ≤ heads.length := by
  have small := count_le (List.Pairwise.filter live nd) (v:=heads)
    (fun _ hx => covers _ (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2)
  obtain ⟨fileBound,bankBound⟩ := size live bs
  have visibleBound := enough live (files bs)
  have eq := (removal live bs).rows.length_eq
  omega

theorem by_directory {k : LSM.Schema} {m : LSM.Current.Directory} {u : IDs}
    {xs : List IDs} {bs : List Bank} {live : Active} (directory : LSM.Current.Valid k u m)
    (ord : LSM.Ordered k xs) (sub : u ⊆ xs.flatten)
    (nd : (contents (files bs)).Nodup)
    (membership : ∀ x, live x = true → x ∈ u ∧ LSM.Fresh k u x) :
    (files (sweep live bs)).length ≤ 3*m.size ∧
    (sweep live bs).length ≤ m.size ∧
    ((contents (files (sweep live bs))).filter live).length ≤ m.size := by
  rw [← LSM.Current.ids_size m]
  exact bound nd (fun x _ h => (directory.live ord sub x).mpr (membership x h))

#print axioms Removal.rows
#print axioms Removal.nd
#print axioms Removal.funds
#print axioms size
#print axioms bound
#print axioms by_directory
end Ticket.Machine.Guard
