import Std

/-!
An independent finite verification of the inherited-base construction.
All weights and times use a common integer tick. Zero attachments carry no
nominal weight. The comparison-dual theorem is separate.
-/
namespace InheritedBase

variable {A : Type}

def total (q : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => q a + total q xs

theorem total_append (q : A → Nat) (xs ys : List A) :
    total q (xs ++ ys) = total q xs + total q ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, ih, Nat.add_assoc]

theorem total_bound (q r : A → Nat) (xs : List A)
    (h : ∀ x ∈ xs, q x ≤ r x) : total q xs ≤ total r xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (by intro a ha; exact h a (by simp [ha]))
    rw [total,total]
    omega

structure Job where
  id : Nat
  start : Nat
  weight : Nat
  positive : 0 < weight

def Job.finish (j : Job) := j.start+j.weight

def Job.working (j : Job) (u : Nat) := j.start ≤ u ∧ u < j.finish

/-- A physical base has a nominal mass cap and no gap in service. -/
structure Base where
  made : Nat
  finish : Nat
  cap : Nat
  jobs : List Job
  mass_le : total Job.weight jobs ≤ cap
  duration_le : finish ≤ made+cap
  finished : ∀ j ∈ jobs, j.finish ≤ finish
  live : ∀ t, made ≤ t → t < finish → ∃ j ∈ jobs, j.working t

/-- The new job starts at the maximum of the present and inherited deadlines. -/
def latest (s : Nat) : List Base → Nat
  | [] => s
  | b :: bs => max b.finish (latest s bs)

def inheritJobs : List Base → List Job
  | [] => []
  | b :: bs => b.jobs ++ inheritJobs bs

theorem latest_ge (s : Nat) (bs : List Base) : s ≤ latest s bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih => rw [latest]; omega

theorem latest_all (s : Nat) (bs : List Base) :
    ∀ b ∈ bs, b.finish ≤ latest s bs := by
  induction bs with
  | nil => simp
  | cons c bs ih =>
    intro b hb
    rw [latest]
    rcases List.mem_cons.mp hb with h | h
    · subst b; omega
    · have := ih b h
      omega

theorem latest_paid (s : Nat) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s) :
    latest s bs ≤ s + total Base.cap bs := by
  induction bs with
  | nil => simp [total,latest]
  | cons b bs ih =>
    have earlier := past b (by simp)
    have prior := b.duration_le
    have tail := ih (by intro c h; exact past c (by simp [h]))
    rw [latest,total]
    omega

theorem inherited_mass (bs : List Base) :
    total Job.weight (inheritJobs bs) ≤ total Base.cap bs := by
  induction bs with
  | nil => simp [inheritJobs,total]
  | cons b bs ih =>
    rw [inheritJobs,total_append,total]
    have := b.mass_le
    omega

theorem inherited_deadlines (s : Nat) (bs : List Base) :
    ∀ j ∈ inheritJobs bs, j.finish ≤ latest s bs := by
  induction bs with
  | nil => simp [inheritJobs]
  | cons b bs ih =>
    intro j hj
    rw [inheritJobs] at hj
    rw [latest]
    rcases List.mem_append.mp hj with h | h
    · have := b.finished j h
      omega
    · have := ih j h
      omega

/-- No service gap during the wait, even when the old master itself is
still waiting. Its predecessors, not the master alone, supply the witness. -/
theorem inherited_wait (s t : Nat) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s)
    (now : s ≤ t) (waiting : t < latest s bs) :
    ∃ j ∈ inheritJobs bs, j.working t := by
  induction bs with
  | nil =>
    simp [latest] at waiting
    omega
  | cons b bs ih =>
    rw [latest] at waiting
    rw [inheritJobs]
    by_cases h : t < b.finish
    · obtain ⟨j,hj,run⟩ := b.live t (Nat.le_trans (past b (by simp)) now) h
      exact ⟨j, List.mem_append.mpr (.inl hj), run⟩
    · obtain ⟨j,hj,run⟩ := ih (by intro c hc; exact past c (by simp [hc])) (by omega)
      exact ⟨j, List.mem_append.mpr (.inr hj), run⟩

def join (s M w id : Nat) (positive : 0 < w) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s)
    (released : total Base.cap bs ≤ M) : Base where
  made := s
  finish := latest s bs + w
  cap := M+w
  jobs := ⟨id,latest s bs,w,positive⟩ :: inheritJobs bs
  mass_le := by
    have := inherited_mass bs
    simp only [total]
    omega
  duration_le := by
    have := latest_paid s bs past
    omega
  finished := by
    intro j hj
    rcases List.mem_cons.mp hj with eq | hin
    · subst j; exact Nat.le_refl _
    · have := inherited_deadlines s bs j hin
      omega
  live := by
    intro t now before
    by_cases started : latest s bs ≤ t
    · exact ⟨⟨id,latest s bs,w,positive⟩, by simp, started, before⟩
    · obtain ⟨j,hj,work⟩ := inherited_wait s t bs past now (by omega)
      exact ⟨j, List.mem_cons.mpr (.inr hj), work⟩

theorem barrier (s M w id : Nat) (positive : 0 < w) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s)
    (released : total Base.cap bs ≤ M)
    (b : Base) (old : b ∈ bs) :
    b.finish ≤ latest s bs ∧ latest s bs ≤ (join s M w id positive bs past released).finish :=
  ⟨latest_all s bs b old, Nat.le_add_right _ _⟩


/- The refined threshold equals the inherited mass plus the fresh job.
No positive charge is issued when old bases alone keep the file alive. -/
def Exact (b : Base) := total Job.weight b.jobs = b.cap

theorem exact_inherited (bs : List Base) (exact_old : ∀ b ∈ bs, Exact b) :
    total Job.weight (inheritJobs bs) = total Base.cap bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h : total Job.weight b.jobs = b.cap := exact_old b (by simp)
    have tail := ih (by intro c hc; exact exact_old c (by simp [hc]))
    rw [inheritJobs,total_append,h,tail,total]

def create (s w id : Nat) (positive : 0 < w) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s) : Base :=
  join s (total Base.cap bs) w id positive bs past (Nat.le_refl _)

theorem create_mass (s w id : Nat) (positive : 0 < w) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s) (exact_old : ∀ b ∈ bs, Exact b) :
    Exact (create s w id positive bs past) := by
  change w + total Job.weight (inheritJobs bs) = total Base.cap bs + w
  rw [exact_inherited bs exact_old, Nat.add_comm]

def revive (s : Nat) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s) : Base where
  made := s
  finish := latest s bs
  cap := total Base.cap bs
  jobs := inheritJobs bs
  mass_le := inherited_mass bs
  duration_le := latest_paid s bs past
  finished := inherited_deadlines s bs
  live := fun t now waiting => inherited_wait s t bs past now waiting

theorem revive_mass (s : Nat) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s) (exact_old : ∀ b ∈ bs, Exact b) :
    Exact (revive s bs past) := exact_inherited bs exact_old

theorem revive_active (s : Nat) (bs : List Base)
    (past : ∀ b ∈ bs, b.made ≤ s)
    (early : ∃ b ∈ bs, s < b.finish) :
    s < (revive s bs past).finish ∧
    ∃ j ∈ (revive s bs past).jobs, j.working s := by
  obtain ⟨b,hb,h⟩ := early
  have bound : s < latest s bs := Nat.lt_of_lt_of_le h (latest_all s bs b hb)
  exact ⟨bound, inherited_wait s s bs past (Nat.le_refl _) bound⟩

theorem exact_charge (M w b pre written : Nat)
    (paid : b ≤ M) (pack : pre < b+w) (cap : written ≤ b+w+pre) :
    written + w + 2*w ≤ 5*w+2*M := by omega

/-- Every portion carried into the new base is paid out of a separate
old release. This also allows other fully expired old files in M. -/
structure Early where
  kept : Base
  oldPrefix : Nat
  firstOutside : Nat
  expiredOutside : Nat
  maximal : kept.cap ≤ oldPrefix + firstOutside
  expired : firstOutside ≤ expiredOutside

theorem all_carried_paid (es : List Early) (M : Nat)
    (supply : total (fun i => i.oldPrefix + i.expiredOutside) es ≤ M) :
    total Base.cap (es.map Early.kept) ≤ M := by
  have one : total Base.cap (es.map Early.kept) =
      total (fun i => i.kept.cap) es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,total]
      have h := ih (by rw [total] at supply; omega)
      rw [h]
  rw [one]
  apply Nat.le_trans _ supply
  apply total_bound
  intro i _
  have := i.maximal
  have h := i.expired
  omega

/- A union-only transition is a function on input labels. No source label
can have two destinations. Any disjoint physical partition is preserved. -/
variable {R F G : Type}

def joined (old : F → R → Prop) (toFile : F → G) (g : G) (x : R) :=
  ∃ f, toFile f = g ∧ old f x

theorem whole_preserved (old : F → R → Prop) (toFile : F → G)
    (part : ∀ x, ∃ f, old f x ∧ ∀ p, old p x → p = f) :
    ∀ x, ∃ g, joined old toFile g x ∧ ∀ p, joined old toFile p x → p = g := by
  intro x
  obtain ⟨f,held,unique⟩ := part x
  refine ⟨toFile f, ⟨f,rfl,held⟩, ?_⟩
  intro g hg
  obtain ⟨p,eq,hp⟩ := hg
  rw [unique p hp] at eq
  exact eq.symm

theorem distinct_sources (toFile : F → G) (source : G → F)
    (out : List G) (belongs : ∀ g ∈ out, toFile (source g) = g)
    (nodup : out.Nodup) :
    (out.map source).Nodup ∧ (out.map source).length = out.length := by
  constructor
  · induction out with
    | nil => simp
    | cons g tail ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp nodup
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
        have h1 := belongs p (by simp [hp])
        have h2 := belongs g (by simp)
        rw [eq,h2] at h1
        exact no (h1.symm ▸ hp)
      · exact ih (by intro x hx; exact belongs x (by simp [hx])) nd
  · simp

/-- A single nominal job supplies at most weight ticks, truncated anywhere. -/
def ticks (j : Job) : Nat → Nat
  | 0 => 0
  | n+1 => ticks j n + if j.start ≤ n ∧ n < j.finish then 1 else 0

theorem count_ticks (j : Job) (n : Nat) :
    ticks j n = min j.weight (n-j.start) := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks,ih]
    unfold Job.finish
    split <;> omega

theorem finite_read (jobs : List Job) (n : Nat) :
    total (fun j => ticks j n) jobs ≤ total Job.weight jobs := by
  apply total_bound
  intro j _
  rw [count_ticks]
  omega

/-- The old bases remain intact in the new file. Their joint mass is at
most the nominal release, and the new prefix is strictly below M+w. -/
theorem positive_charge (bs : List Base) (M w pre written : Nat)
    (payment : total Base.cap bs ≤ M)
    (prefix_cap : pre < M+w)
    (write_cap : written ≤ w+total Job.weight (inheritJobs bs)+pre) :
    written+w+2*w ≤ 5*w+2*M := by
  have := inherited_mass bs
  omega

structure Repair where
  root : Base
  pre : Nat
  price : Nat
  pre_le : pre < root.cap
  write_le : price ≤ total Job.weight root.jobs + pre

theorem zero_residual (rs : List Repair) (M : Nat)
    (paid : total (fun r => r.root.cap) rs ≤ M) :
    total Repair.price rs ≤ 2*M := by
  induction rs generalizing M with
  | nil => simp [total]
  | cons r rs ih =>
    rw [total] at paid
    rw [total]
    have tail := ih (M-r.root.cap) (by omega)
    have := r.root.mass_le
    have h := r.pre_le
    have w := r.write_le
    omega

/-- A zero archive opens only when no earlier pool can still protect
the witness. An expired pool cannot cause a positive residual delay. -/
theorem zero_now (made born deadline poolEnd t : Nat)
    (held : born ≤ made → deadline ≤ poolEnd) (expired : poolEnd ≤ t)
    (active : t < deadline) : made < born := by
  by_cases h : born ≤ made
  · have := held h
    omega
  · omega

#print axioms create_mass
#print axioms revive_mass
#print axioms revive_active
#print axioms exact_charge
#print axioms all_carried_paid
#print axioms inherited_wait
#print axioms join
#print axioms barrier
#print axioms whole_preserved
#print axioms distinct_sources
#print axioms finite_read
#print axioms positive_charge
#print axioms zero_residual
#print axioms zero_now
end InheritedBase
