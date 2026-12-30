import Refresh

namespace Ticket.Dyadic.Latest
open Machine Machine.Raw LSM LSM.Discard LSM.Surface

theorem subset_flat {a b : Path.Frame} (k : Schema) (h : a ⊆ b) :
    a.flatMap (payload k) ⊆ b.flatMap (payload k) := by
  intro x hx
  obtain ⟨f,hf,xf⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨f,h hf,xf⟩

theorem unique_after_filter (k : Schema) (p : IDs → Bool) {c : Path.Frame}
    (nd : (c.flatMap (payload k)).Nodup) :
    ((c.filter p).flatMap (payload k)).Nodup := by
  induction c with
  | nil => exact .nil
  | cons f c ih =>
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append] at nd
    rw [List.filter_cons]
    split
    · rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
      exact ⟨nd.1,ih nd.2.1,fun x hx y hy =>
        nd.2.2 x hx y (subset_flat k List.filter_sublist.subset hy)⟩
    · exact ih nd.2.1

def changed (fs : List Path.Frame) (i : Nat) :=
  Path.New (Path.state fs i) (Path.view fs i)

def charged (k : Schema) (fs : List Path.Frame) (i : Nat) :=
  (changed fs i).flatMap (payload k)

theorem forced_versions {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) :
    let ours := output k xs obs
    (charged k ours i).Nodup ∧ charged k ours i ⊆ charged k cmp i ∧
    (Path.view ours i).length ≤ (Path.view cmp i).length := by
  refine ⟨unique_after_filter k _ ((Surface.latest ord u obs).nodup hi),?_,
    read_minimal u ord obs refresh hi cover⟩
  intro x hx
  obtain ⟨f,hf,xf⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr (forced u ord obs refresh hi cover hf xf)

theorem changed_sub {k : Schema} {xs : List IDs} {fs : List Path.Frame}
    (good : Raw.Covers xs fs) {i : Nat} (hi : i < xs.length) :
    charged k fs i ⊆ arrived xs i := by
  intro x hx
  obtain ⟨f,hf,xf⟩ := List.mem_flatMap.mp hx
  exact view_sub good hi f (Path.mem_new.mp hf).1 (mem_payload.mp xf).1

theorem step_drop {cs : List Path.Frame} {i : Nat} (hi : i < cs.length) :
    cs.drop i = Path.view cs i :: cs.drop (i+1) := by
  rw [Path.view_get hi,List.drop_eq_getElem_cons hi]

#print axioms Ticket.Dyadic.Latest.forced_versions
end Ticket.Dyadic.Latest
