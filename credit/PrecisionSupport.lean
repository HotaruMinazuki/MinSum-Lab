import PrecisionFast

/-! The controller is supported entirely on arrived IDs. This auxiliary
proof is independent of legality and of the chosen observations. -/
namespace Ticket.Dyadic.Cached
open Machine Machine.Raw Machine.Raw.Fractional Machine.Jump Machine.Scale

def Inside (ids : IDs) (bs : List Bank) := contents (files bs) ⊆ ids

theorem assembled_ids (r : Chunk) (fs : List Chunk) (bs : List Bank) :
    Inside (r.xs ++ contents (fs ++ files bs)) (assemble r fs bs) := by
  unfold Inside
  by_cases zero : r.mass = 0
  · by_cases empty : r.xs = []
    · simp [assemble,zero,empty]
    · intro x hx
      simp [assemble,zero,empty,Bank.main,collect] at hx ⊢
      exact hx.imp_right (fun h => Or.inr h)
  · let q := ranked (fs ++ files (takeIn r.due bs))
    let z := pack q r.mass
    have perm : (z.1 ++ z.2 ++ files (leave r.due bs)).Perm (fs ++ files bs) := by
      have split : (z.1 ++ z.2).Perm (fs ++ files (takeIn r.due bs)) := by
        unfold z q
        rw [packed_parts]
        exact ranked_perm _
      apply (split.append_right _).trans
      rw [List.append_assoc]
      exact (adopt_perm r.due bs).append_left fs
    have all : (contents (z.1 ++ z.2 ++ files (leave r.due bs))).Perm
          (contents (fs ++ files bs)) := perm.flatMap_right _
    rw [assemble,if_neg zero]
    change contents (files (⟨r,collect z.1,z.2⟩ :: leave r.due bs)) ⊆ _
    intro x hx
    apply ((all.append_left r.xs).mem_iff).mp
    simpa [Bank.main,collect,List.append_assoc] using hx

theorem harvest_ids (t : Nat) (fresh : IDs) (bs : List Bank) :
    let a := takeAll t fresh bs
    a.stacked ++ contents a.saved ⊆ fresh ++ contents (files bs) := by
  intro a x hx
  have h := (take_funds t fresh bs).ids x
  have eq : (a.stacked ++ contents a.saved).count x =
      (fresh ++ contents (files bs)).count x := by
    rw [List.count_append,List.count_append]
    exact h
  exact List.count_pos_iff.mp (eq ▸ tagged hx)

theorem execute_local {ids fresh : IDs} {bs : List Bank} {p r : Nat → Nat}
    (t : Nat) (old : Inside ids bs) (new : fresh ⊆ ids) (same : ∀ x ∈ ids, p x = r x) :
    Inside ids (execute t p fresh bs) ∧ execute t p fresh bs = execute t r fresh bs := by
  let a := takeAll t fresh bs
  have available : a.stacked ++ contents a.saved ⊆ ids := by
    intro x hx
    have source := harvest_ids t fresh bs hx
    exact (List.mem_append.mp source).elim (fun h => new h) (fun h => old h)
  constructor
  · intro x hx
    exact available (assembled_ids (a.root p t) a.pool a.idle hx)
  · apply read_only_released
    intro x hx
    exact same x (available (List.mem_append_left _ (List.mem_append_left _ hx)))

theorem waiting_local {ids : IDs} {bs : List Bank} {p r : Nat → Nat}
    (t n : Nat) (old : Inside ids bs) (same : ∀ x ∈ ids, p x = r x) :
    Inside ids (blankRun p t bs n) ∧ blankRun p t bs n = blankRun r t bs n := by
  induction n generalizing t bs with
  | zero => exact ⟨old,rfl⟩
  | succ n ih =>
    obtain ⟨support,equal⟩ := execute_local (fresh:=[]) t old (by simp) same
    change Inside ids (blankRun p (t+1) (execute t p [] bs) n) ∧
      blankRun p (t+1) (execute t p [] bs) n = blankRun r (t+1) (execute t r [] bs) n
    rw [← equal]
    exact ih _ support

theorem segment_local {ids fresh : IDs} {bs : List Bank} {p r : Nat → Nat}
    (t n : Nat) (old : Inside ids bs) (new : fresh ⊆ ids) (same : ∀ x ∈ ids, p x = r x) :
    Inside ids (Jump.segment p t fresh bs n) ∧
      Jump.segment p t fresh bs n = Jump.segment r t fresh bs n := by
  cases n with
  | zero => exact ⟨old,rfl⟩
  | succ n =>
    obtain ⟨support,equal⟩ := execute_local t old new same
    rw [Jump.segment,Jump.segment,Jump.fast_eq,Jump.fast_eq,← equal]
    exact waiting_local _ _ support same

def Supported (c : Live) := Inside c.seen c.pools

theorem update_local {c : Live} {i : Nat} {fresh : IDs} {p r : Nat → Fee}
    (old : Supported c) (same : ∀ x ∈ c.seen ++ fresh, p x = r x) :
    Supported (fastUpdate c i fresh p) ∧ fastUpdate c i fresh p = fastUpdate c i fresh r := by
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map p))
  let bs := c.pools.map (bank (d/c.grid))
  have prices : ids.map p = ids.map r := List.map_congr_left same
  have scaled : Inside ids bs := by
    unfold Inside bs
    rw [files_scale,contents_scale]
    intro x hx
    exact List.mem_append_left _ (old hx)
  have current : fresh ⊆ ids := fun _ h => List.mem_append_right _ h
  have fees : ∀ x ∈ ids, (p x).units d = (r x).units d := by
    intro x hx
    rw [same x hx]
  obtain ⟨valid,agree⟩ := segment_local (i*d) d scaled current fees
  refine ⟨valid,?_⟩
  unfold ids at prices
  simp only [fastUpdate,← prices]
  exact congrArg (fun pools => Live.mk ids d pools) agree

#print axioms assembled_ids
#print axioms update_local
end Ticket.Dyadic.Cached

