import FileSurface

/-! An output consumes one old or new input. Every new output other
than a stand-alone fresh batch consumes at least two. Keep the charge
for that one possible exception separate from the file count. -/
namespace Ticket.Machine.Whole.Count
open Raw
variable {A B : Path.Frame} {b : IDs}

theorem lean_step (m : Merge A b B) (nd : B.flatten.Nodup)
    (mixed : ¬Path.Seen b (Path.New A B)) :
    B.length + (Path.New A B).length ≤ A.length + (if b=[] then 0 else 1) := by
  have reach : Reaches A [b] B := by
    refine ⟨?_,m.files,?_⟩
    · exact fun f hf => m.whole f (List.perm_append_comm.subset hf)
    · rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact m.records.trans List.perm_append_comm
  have need : ∀ g ∈ B, 1+(if ¬Path.Seen g A then 1 else 0) ≤
      (inputs (A++[b]) g).length := by
    intro g hg
    have same := reach.assembled nd hg
    generalize eq : inputs (A++[b]) g = t at same ⊢
    cases t with
    | nil =>
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (m.files g hg)
      have no := same.1 x hx
      simp at no
    | cons f fs =>
      cases fs with
      | nil =>
        have here : f ∈ inputs (A++[b]) g := by simp [eq]
        have member := (List.mem_filter.mp here).1
        have one : Path.Same g f := by simpa using same
        by_cases seen : Path.Seen g A
        · simp [seen]
        rcases List.mem_append.mp member with old|new
        · exact False.elim (seen ⟨f,old,one⟩)
        rw [List.mem_singleton] at new
        subst f
        exact False.elim (mixed ⟨g,Path.mem_new.mpr ⟨hg,seen⟩,one.symm⟩)
      | cons f fs =>
        rw [List.length_cons,List.length_cons]
        split <;> omega
  have high := Nat.le_trans (required need) (available nd _)
  rw [append,batches,batches] at high
  have less := cap A
  omega

#print axioms lean_step
end Ticket.Machine.Whole.Count

namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dyadic

theorem deposit_grid {xs : List IDs} {p r : Nat → Nat → Nat} {q : Nat}
    {err : Nat → Nat} {cmp : List Path.Frame}
    (nz : 0<q) (u : valid xs) (pos : Active xs p) (fall : Falling xs p)
    (down : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    (room : Fuse.Room xs err q) (cover : Raw.Covers xs cmp) :
    score (dynamic xs p fall) q (online xs p q) ≤
      deposits xs r down q nz + 3*score (dynamic xs r down) q cmp ∧
    Path.build (dynamic xs p fall) (online xs p q) ≤
      deposits xs r down q nz + 2*score (dynamic xs r down) q cmp := by
  by_cases live : ∃ x, birth xs x < xs.length
  · have both := after_rounding nz u pos fall down step room (f:=fun _ => 0)
      (fun _ _ _ _ => Nat.zero_le _) live cover
    omega
  · have nil := no_input nz u pos fall live
    unfold score at nil ⊢
    omega

#print axioms deposit_grid
end Ticket.Threshold.Changing
