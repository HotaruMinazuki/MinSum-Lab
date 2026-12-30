import FilePhysical
import OnlyBatch
import IoOptimal

/-! Count ordinary outputs separately from an output consisting of
exactly the fresh batch. For that one output the comparator also pays
at least the rounded size of the entire batch. -/
namespace Ticket.Threshold.Packing
open Machine Machine.Raw Machine.Whole Machine.Whole.Count Continuum Dyadic
noncomputable section

def volume (w : Nat → ℝ) (f : IDs) := (f.map w).sum
def pages (j : Nat) (w : Nat → ℝ) (fs : Path.Frame) :=
  (fs.map fun f => Latest.minimum j (volume w f)).sum

theorem admissible {j : Nat} (hj : j ≤ 1) : Blocks.Admissible (Latest.minimum j) 1 := by
  intro z nz
  rw [Nat.cast_one,Latest.minimum,Nat.cast_max]
  exact ⟨(Nat.le_ceil z).trans (le_max_right _ _),
    max_le ((Nat.cast_le.mpr hj).trans (by simpa using nz))
      (Nat.ceil_lt_add_one nz).le⟩

theorem allowance {j : Nat} (hj : j ≤ 1) {w : Nat → ℝ} {fs : Path.Frame}
    (nn : ∀ f ∈ fs, 0 ≤ volume w f) :
    (pages j w fs : ℝ) ≤ (fs.map (volume w)).sum + fs.length := by
  simpa only [Nat.cast_one,mul_one,pages] using
    (Blocks.sum_blocks (f:=volume w) (admissible hj) nn).2

theorem except_one {j : Nat} (hj : j ≤ 1) {w : Nat → ℝ} {fs : Path.Frame}
    (nn : ∀ f ∈ fs, 0 ≤ volume w f) {g : IDs} (mem : g ∈ fs) :
    (pages j w fs : ℝ) + volume w g + 1 ≤
      (fs.map (volume w)).sum + fs.length + (Latest.minimum j (volume w g) : ℝ) := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem mem
  have bound := allowance hj (w:=w) (fs:=s++t)
    (fun f hf => nn f (by simp at hf ⊢; tauto))
  simp only [pages,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at bound ⊢
  linarith

theorem local_bill {j : Nat} (hj : j ≤ 1) {A B C : Path.Frame} {b : IDs}
    (m : Merge A b B) (nd : B.flatten.Nodup) (nb : b.Nodup)
    {w : Nat → ℝ} (nn : ∀ f ∈ Path.New A B, 0 ≤ volume w f)
    (lower : volume w b ≤ (C.map (volume w)).sum)
    (pos : ∀ f ∈ C, 0 ≤ volume w f) (nonempty : b ≠ [] → C ≠ []) :
    (pages j w (Path.New A B) : ℝ) + volume w b + B.length ≤
      ((Path.New A B).map (volume w)).sum + A.length +
      ((if b=[] then 0 else 1 : Nat) : ℝ) + (pages j w C : ℝ) := by
  by_cases pure : Path.Seen b (Path.New A B)
  · obtain ⟨g,hg,same⟩ := pure
    have ne := m.files g (Path.mem_new.mp hg).1
    have nz : b ≠ [] := fun eq => by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
      have no := same.2 x hx
      simp [eq] at no
    have single := (frame_ok nd m.files).2 g (Path.mem_new.mp hg).1
    have eq : volume w b = volume w g :=
      ((LSM.Descriptor.perm_of_same nb single same).map w).sum_eq
    have cost := except_one hj nn hg
    rw [← eq] at cost
    have count := (Nat.cast_le (α:=ℝ)).mpr (step m nd)
    have paid : (Latest.minimum j (volume w b) : ℝ) ≤ (pages j w C : ℝ) :=
      Nat.cast_le.mpr (Latest.pack j (volume w) (nonempty nz) lower)
    rw [if_neg nz] at count ⊢
    push_cast at count ⊢
    linarith only [cost,count,paid]
  · have count := (Nat.cast_le (α:=ℝ)).mpr (lean_step m nd pure)
    have paid : volume w b ≤ (pages j w C : ℝ) :=
      lower.trans (Blocks.sum_blocks (f:=volume w) (admissible hj) pos).1
    rw [Nat.cast_add,Nat.cast_add] at count
    linarith only [count,allowance hj nn,paid]

#print axioms local_bill
end
end Ticket.Threshold.Packing
