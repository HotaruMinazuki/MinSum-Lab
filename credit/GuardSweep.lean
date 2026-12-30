import CurrentStream

/-! A modified scheduler may remove dead whole banks. Within a retained
bank keep its main file, all live outer files, and a single earliest
outer witness for the crossing inequality. The latter cannot be removed
merely because its payload went stale. -/
namespace Ticket.Machine.Guard

abbrev Active := Nat → Bool

def visible (live : Active) (f : Chunk) := f.xs.any live
def occupied (live : Active) (b : Bank) := b.files.any (visible live)

def crossing (b : Bank) (f : Chunk) := decide (b.root.mass ≤ b.pre.mass + f.mass)

/-- Fit.cross guarantees a witness at the earliest deadline. A heap
maintaining the stronger invariant can use its root immediately. -/
def candidates (b : Bank) := ranked (b.rest.filter (crossing b))

def thin (live : Active) (b : Bank) : Bank :=
  { b with rest :=
      match candidates b with
      | [] => b.rest.filter (visible live)
      | g::_ => g :: (b.rest.erase g).filter (visible live) }

def part (live : Active) (b : Bank) : List Bank :=
  if occupied live b then [thin live b] else []

def sweep (live : Active) (bs : List Bank) := bs.flatMap (part live)

theorem candidate {b : Bank} {g : Chunk} :
    g ∈ candidates b ↔ g ∈ b.rest ∧ b.root.mass ≤ b.pre.mass + g.mass := by
  rw [candidates,(ranked_perm _).mem_iff,List.mem_filter,crossing,decide_eq_true_eq]

theorem witness {m : Model} {s : Clocks} {t : Nat} {b : Bank} (ok : Fit m s t b)
    {f : Chunk} (hf : f ∈ b.rest) :
    ∃ g tail, candidates b = g::tail ∧ g ∈ b.rest ∧ g.due ≤ f.due ∧
      b.root.mass ≤ b.pre.mass + g.mass := by
  obtain ⟨z,hz,early,big⟩ := ok.cross f hf
  have mem := candidate.mpr ⟨hz,big⟩
  have sorted : (candidates b).Pairwise (fun x y => x.due ≤ y.due) := by_due _
  cases eq : candidates b with
  | nil => rw [eq] at mem; contradiction
  | cons g tail =>
    have first : g ∈ candidates b := by rw [eq]; exact List.mem_cons_self
    obtain ⟨inside,high⟩ := candidate.mp first
    refine ⟨g,tail,rfl,inside,?_,high⟩
    rw [eq] at mem sorted
    rcases List.mem_cons.mp mem with rfl|later
    · exact early
    · exact Nat.le_trans ((List.pairwise_cons.mp sorted).1 z later) early

theorem outer_subset (live : Active) (b : Bank) : (thin live b).rest ⊆ b.rest := by
  intro f hf
  simp only [thin] at hf
  cases eq : candidates b with
  | nil =>
    rw [eq] at hf
    exact (List.mem_filter.mp hf).1
  | cons g tail =>
    rw [eq] at hf
    rcases List.mem_cons.mp hf with rfl|later
    · exact (candidate.mp (by rw [eq]; exact List.mem_cons_self)).1
    · exact List.erase_sublist.subset (List.mem_filter.mp later).1

theorem fit {m : Model} {s : Clocks} {t : Nat} {b : Bank} (ok : Fit m s t b)
    (live : Active) : Fit m s t (thin live b) := by
  refine ⟨ok.real,ok.endOk,ok.zero,ok.base,ok.head,ok.headDue,
    fun f h => ok.ext f (outer_subset live b h),?_⟩
  intro f hf
  obtain ⟨g,tail,eq,_,early,big⟩ := witness ok (outer_subset live b hf)
  exact ⟨g,by simp only [thin,eq,List.mem_cons_self],early,big⟩

theorem sweep_fit {m : Model} {s : Clocks} {t : Nat} {bs : List Bank}
    (ok : ∀ b ∈ bs, Fit m s t b) (live : Active) :
    ∀ b ∈ sweep live bs, Fit m s t b := by
  intro b hb
  obtain ⟨a,ha,member⟩ := List.mem_flatMap.mp hb
  rw [part] at member
  split at member
  · obtain rfl := List.mem_singleton.mp member
    exact fit (ok a ha) live
  · contradiction

theorem plan {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {fresh : IDs}
    (ok : ∀ b ∈ bs, Fit m s t b) (live : Active)
    (birth : ∀ x ∈ fresh, m.born x ≤ t ∧ s.release x ≤ t ∧ s.fence x ≤ t) :
    Plan m s t (takeAll t fresh (sweep live bs)) :=
  take_plan (sweep_fit ok live) birth

structure Removal (live : Active) (before after : List Chunk) : Prop where
  deleted : ∃ gone, (after ++ gone).Perm before ∧ ∀ f ∈ gone, visible live f = false

theorem keep_active (live : Active) (fs : List Chunk) :
    Removal live fs (fs.filter (visible live)) := by
  refine ⟨_,List.filter_append_perm _ _,?_⟩
  intro f hf
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hf).2

theorem kept (live : Active) (b : Bank) : Removal live b.files (thin live b).files := by
  have ext : Removal live b.rest (thin live b).rest := by
    simp only [thin]
    cases eq : candidates b with
    | nil => exact keep_active _ _
    | cons g tail =>
      have hg : g ∈ b.rest := (candidate.mp (by rw [eq]; exact List.mem_cons_self)).1
      obtain ⟨gone,perm,dead⟩ := (keep_active live (b.rest.erase g)).deleted
      exact ⟨gone,(List.Perm.cons g perm).trans (List.perm_cons_erase hg).symm,dead⟩
  obtain ⟨gone,perm,dead⟩ := ext.deleted
  exact ⟨gone,List.Perm.cons b.main perm,dead⟩

theorem part_removal (live : Active) (b : Bank) :
    Removal live b.files (files (part live b)) := by
  rw [part]
  split
  · simpa only [files,List.flatMap_cons,List.flatMap_nil,List.append_nil] using kept live b
  · rename_i dead
    refine ⟨b.files,List.Perm.refl _,?_⟩
    intro f hf
    exact Bool.eq_false_iff.mpr (fun yes => dead (List.any_eq_true.mpr ⟨f,hf,yes⟩))

theorem Removal.append {live : Active} {a b c d : List Chunk}
    (left : Removal live a b) (right : Removal live c d) :
    Removal live (a ++ c) (b ++ d) := by
  obtain ⟨p,hp,dp⟩ := left.deleted
  obtain ⟨q,hq,dq⟩ := right.deleted
  refine ⟨p++q,?_,?_⟩
  · have mid : (d ++ p).Perm (p ++ d) := List.perm_append_comm
    have swap := (mid.append_left b).append_right q
    simp only [List.append_assoc] at swap
    have done := hp.append hq
    simp only [List.append_assoc] at done ⊢
    exact swap.trans done
  · intro f hf
    exact (List.mem_append.mp hf).elim (dp _) (dq _)

theorem removal (live : Active) (bs : List Bank) :
    Removal live (files bs) (files (sweep live bs)) := by
  induction bs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons b bs ih =>
    change Removal live (b.files ++ files bs) (files (part live b ++ sweep live bs))
    rw [files_add]
    exact (part_removal live b).append ih

#print axioms witness
#print axioms sweep_fit
#print axioms plan
#print axioms removal
end Ticket.Machine.Guard
