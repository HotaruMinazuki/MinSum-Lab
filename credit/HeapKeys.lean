import Drain

/-! A local invariant for canonical queue keys. Each physical file is
nonempty. The multiplicity of every resident ID is at most its input
multiplicity. These facts suffice for strict tie-breaking. -/
namespace Ticket.Machine.Leftist
open Scale

def Real (bs : List Bank) :=
  ∀ b ∈ bs, b.root.xs ≠ [] ∧ ∀ f ∈ b.rest, f.xs ≠ []

def Usage (u : IDs) (bs : List Bank) :=
  ∀ x, (contents (files bs)).count x ≤ u.count x

structure Holds (u : IDs) (bs : List Bank) : Prop where
  real : Real bs
  usage : Usage u bs

structure Ready (fresh : IDs) (bs : List Bank) : Prop where
  real : Real bs
  unique : (fresh ++ contents (files bs)).Nodup

theorem ready {u fresh : IDs} {bs : List Bank} (prev : Holds u bs)
    (nd : (u ++ fresh).Nodup) : Ready fresh bs := by
  refine ⟨prev.real,contents_unique ?_⟩
  intro x
  have bound := Raw.count_once nd x
  have old := prev.usage x
  rw [List.count_append] at bound ⊢
  split at bound <;> omega

theorem no_batch {u : IDs} {bs : List Bank} (prev : Holds u bs)
    (nd : u.Nodup) : Ready [] bs := ready prev (by simpa)

theorem real_files {bs : List Bank} (real : Real bs) :
    ∀ f ∈ files bs, f.xs ≠ [] := by
  intro f hf
  obtain ⟨b,hb,part⟩ := List.mem_flatMap.mp hf
  obtain ⟨head,rest⟩ := real b hb
  rcases List.mem_cons.mp part with rfl|mem
  · simp [Bank.main,head]
  · exact rest f mem

theorem unique_harvest {t : Nat} {fresh : IDs} {bs : List Bank} (start : Ready fresh bs) :
    let a := takeAll t fresh bs
    (a.saved.map lowID).Nodup := by
  let a := takeAll t fresh bs
  have count := take_funds t fresh bs
  apply distinct
  · apply contents_unique
    intro x
    have low := count.ids x
    have high := Raw.count_once start.unique x
    rw [List.count_append] at high
    split at high <;> omega
  · exact fun f hf => real_files start.real _ (count.origin _ hf)

theorem unique_short {a : Harvest} {tail : List Bank}
    (nd : ((Stack.extend a tail).saved.map lowID).Nodup) :
    (a.saved.map lowID).Nodup := by
  have eq : (Stack.extend a tail).saved = a.saved ++ files tail := by
    simp [Stack.extend,Harvest.saved,List.append_assoc]
  rw [eq,List.map_append] at nd
  exact (List.pairwise_append.mp nd).1

theorem candidate_keys {a : Harvest} (nd : (a.saved.map lowID).Nodup) (d : Nat) :
    ((a.pool ++ files (takeIn d a.idle)).map lowID).Nodup := by
  have perm : (a.pool ++ files (takeIn d a.idle) ++ files (leave d a.idle)).Perm a.saved := by
    rw [List.append_assoc]
    exact (adopt_perm _ _).append_left _
  have all := (perm.map lowID).nodup_iff.mpr nd
  rw [List.map_append] at all
  exact (List.pairwise_append.mp all).1

theorem held_zero {t : Nat} {fresh : IDs} {bs : List Bank} (real : Real bs) :
    (takeAll t fresh bs).held = [] → (takeAll t fresh bs).carry = 0 := by
  induction bs with
  | nil => intro; rfl
  | cons b bs ih =>
    have head := (real b List.mem_cons_self).1
    have root : (Harvest.wake t b).held = [] → (Harvest.wake t b).carry = 0 := by
      rw [Harvest.wake]
      split
      · intro; rfl
      · split <;> simp [head]
    have tail := ih (fun c hc => real c (List.mem_cons_of_mem _ hc))
    simp only [takeAll,Harvest.plus,List.append_eq_nil_iff]
    rintro ⟨left,right⟩
    rw [root left,tail right,Nat.add_zero]

theorem real_root {t : Nat} {fresh : IDs} {bs : List Bank} (real : Real bs)
    (p : Nat → Nat) :
    let r := (takeAll t fresh bs).root p t
    r.mass ≠ 0 → r.xs ≠ [] := by
  intro r nz no
  obtain ⟨out,held⟩ := List.append_eq_nil_iff.mp no
  have carry := held_zero (t:=t) (fresh:=fresh) real held
  apply nz
  simp [r,Harvest.root,Harvest.limit,Harvest.weight,out,carry]

theorem real_after {t : Nat} {fresh : IDs} {bs : List Bank} (real : Real bs)
    (p : Nat → Nat) : Real (execute t p fresh bs) := by
  let a := takeAll t fresh bs
  let r := a.root p t
  have idle : Real a.idle := fun b hb => real b ((Stack.idle_info t fresh bs).1.subset hb)
  change Real (assemble r a.pool a.idle)
  rw [assemble]
  split
  · split
    · exact idle
    · next present =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact ⟨present,by simp⟩
      · exact idle b mem
  · next pos =>
    let q := ranked (a.pool ++ files (takeIn r.due a.idle))
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · refine ⟨real_root real p pos,?_⟩
      intro f hf
      have part : f ∈ (pack q r.mass).1 ++ (pack q r.mass).2 := List.mem_append_right _ hf
      rw [packed_parts] at part
      have candidate := (ranked_perm _).mem_iff.mp part
      rcases List.mem_append.mp candidate with pool|old
      · exact real_files real _ ((take_funds t fresh bs).origin _ (List.mem_append_left _ pool))
      · obtain ⟨b,hb,entry⟩ := List.mem_flatMap.mp old
        exact real_files idle _ (List.mem_flatMap.mpr ⟨b,(adopted.mp hb).1,entry⟩)
    · exact idle b (outside.mp mem).1

theorem count_assembled (r : Chunk) (fs : List Chunk) (bs : List Bank) (x : Nat) :
    (contents (files (assemble r fs bs))).count x ≤
      r.xs.count x + (contents (fs ++ files bs)).count x := by
  by_cases free : r.mass = 0
  · rw [assemble,if_pos free]
    split <;> simp [Bank.main,collect,List.count_append] <;> omega
  · let q := ranked (fs ++ files (takeIn r.due bs))
    let z := pack q r.mass
    have perm : (z.1 ++ z.2 ++ files (leave r.due bs)).Perm (fs ++ files bs) := by
      have split : (z.1 ++ z.2).Perm (fs ++ files (takeIn r.due bs)) := by
        unfold z q
        rw [packed_parts]
        exact ranked_perm _
      apply (split.append_right _).trans
      rw [List.append_assoc]
      exact (adopt_perm r.due bs).append_left _
    have all : (contents (z.1 ++ z.2 ++ files (leave r.due bs))).Perm
          (contents (fs ++ files bs)) := perm.flatMap_right _
    rw [assemble,if_neg free]
    change (contents (files (⟨r,collect z.1,z.2⟩ :: leave r.due bs))).count x ≤ _
    rw [← all.count_eq x]
    simp [Bank.main,collect,List.count_append]

theorem execute_holds {u : IDs} {bs : List Bank} (old : Holds u bs) (t : Nat)
    (fresh : IDs) (p : Nat → Nat) : Holds (u ++ fresh) (execute t p fresh bs) := by
  refine ⟨real_after old.real p,?_⟩
  let a := takeAll t fresh bs
  intro x
  have bound := count_assembled (a.root p t) a.pool a.idle x
  have eq : a.stacked.count x + (contents a.saved).count x =
      fresh.count x + (contents (files bs)).count x := (take_funds t fresh bs).ids _
  have low := old.usage x
  rw [List.count_append]
  apply Nat.le_trans bound
  change a.stacked.count x + (contents a.saved).count x ≤ _
  omega

theorem blank_holds {u : IDs} {bs : List Bank} (old : Holds u bs)
    (t : Nat) (p : Nat → Nat) (n : Nat) : Holds u (Jump.blankRun p t bs n) := by
  induction n generalizing t bs with
  | zero => exact old
  | succ n ih =>
    have next := execute_holds old t [] p
    rw [List.append_nil] at next
    exact ih next (t+1)

theorem scaled_holds {u : IDs} {bs : List Bank} (old : Holds u bs) (k : Nat) :
    Holds u (bs.map (bank k)) := by
  constructor
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    refine ⟨(old.real b hb).1,?_⟩
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact (old.real b hb).2 g hg
  · rw [Usage,files_scale,contents_scale]
    exact old.usage

#print axioms unique_harvest
#print axioms execute_holds
end Ticket.Machine.Leftist

