import Batches

/-! An exactly optimal class, allowing arbitrarily many pure reads.
Every nonempty batch writes all keys in the current universe. A single
key with any sequence of versions, tombstones and expiries is included. -/
namespace Ticket.Dyadic.Latest
open Machine Machine.Raw LSM LSM.Discard LSM.Surface

def Refreshes (k : Schema) (xs : List IDs) :=
  ∀ i, i < xs.length → Raw.get xs i ≠ [] →
    ∀ x ∈ arrived xs i, ∃ y ∈ Raw.get xs i, k.key x = k.key y

theorem one_key {k : Schema} {xs : List IDs} {a : Nat}
    (constant : ∀ x ∈ xs.flatten, k.key x = a) : Refreshes k xs := by
  intro i _ present x hx
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ present
  exact ⟨y,hy,(constant x (arrived_sub xs i hx)).trans (constant y (get_mem hy)).symm⟩

theorem last_arrival {k : Schema} {xs : List IDs} (u : valid xs)
    (ord : LSM.Ordered k xs) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length)
    {x y : Nat} (hx : x ∈ arrived xs i) (live : Fresh k (arrived xs i) x)
    (hy : y ∈ arrived xs i) : birth xs y ≤ birth xs x := by
  apply Nat.le_of_not_gt
  intro lt
  have le := (in_universe hi).mp hy
  have h := Nat.lt_of_le_of_lt le hi
  have there := (at_birth u h y).mpr rfl
  have batch : Raw.get xs (birth xs y) ≠ [] := by
    intro nil
    rw [nil] at there
    contradiction
  obtain ⟨z,hz,same⟩ := refresh (birth xs y) h batch x
    ((in_universe h).mpr (Nat.le_of_lt lt))
  have now := (at_birth u h z).mp hz
  have born := (in_universe hi).mpr (now ▸ le : birth xs z ≤ i)
  have newer := ord.later x (arrived_sub xs i hx) z (get_mem hz) same
    (Nat.lt_of_lt_of_eq lt now.symm)
  exact Nat.not_lt_of_ge (live z born same.symm) newer

theorem single {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length) :
    (Path.view (output k xs obs) i).length ≤ 1 := by
  by_cases empty : arrived xs i = []
  · have none := width u ord obs hi (keys:=[]) (by intro x h; rw [empty] at h; contradiction)
    exact Nat.le_trans none (Nat.zero_le _)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨z,hz,fz,_⟩ := newest k hx
  apply by_batch u ord obs hi [birth xs z]
  intro y hy fy
  exact List.mem_singleton.mpr (Nat.le_antisymm (last_arrival u ord refresh hi hz fz hy)
    (last_arrival u ord refresh hi hy fy hz))

theorem here_iff {xs : List IDs} {fs : List Path.Frame} {i x : Nat}
    (good : Raw.Covers xs fs) (hi : i < xs.length) :
    x ∈ arrived xs i ↔ ∃ g ∈ Path.view fs i, x ∈ g := by
  have len : i < fs.length := by rw [← good.1]; exact hi
  rw [Path.view_get len]
  exact (good.2 i len).2.2 x

theorem prior_iff {xs : List IDs} {fs : List Path.Frame} {i x : Nat}
    (good : Raw.Covers xs fs) (hi : i < xs.length) :
    birth xs x < i ↔ ∃ g ∈ Path.state fs i, x ∈ g := by
  cases i with
  | zero => simp [Path.state]
  | succ j =>
    have into := Nat.lt_trans (Nat.lt_succ_self j) hi
    rw [Path.state,← here_iff good into,in_universe into]
    exact Nat.lt_succ_iff

theorem at_most_one {c : Path.Frame} (size : c.length ≤ 1)
    {f : IDs} (hf : f ∈ c) : c = [f] := by
  have some := List.length_pos_of_mem hf
  obtain ⟨g,hg⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm size some)
  rw [hg,List.mem_singleton] at hf
  rw [hg,hf]

theorem read_minimal {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) :
    (Path.view (output k xs obs) i).length ≤ (Path.view cmp i).length := by
  by_cases empty : Path.view (output k xs obs) i = []
  · rw [empty]; exact Nat.zero_le _
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨hx,_,_⟩ := active u ord hi hf
  obtain ⟨g,hg,_⟩ := (here_iff cover hi).mp hx
  exact Nat.le_trans (single u ord obs refresh hi) (List.length_pos_of_mem hg)

theorem never_old {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length)
    {f : IDs} (hf : f ∈ Path.New (Path.state (output k xs obs) i)
      (Path.view (output k xs obs) i)) :
    ∃ x ∈ arrived xs i, birth xs x = i := by
  let fs := output k xs obs
  have good := (certified u ord obs).1
  obtain ⟨keep,no⟩ := Path.mem_new.mp hf
  have nonempty := (active u ord hi keep).1
  have solo := at_most_one (single u ord obs refresh hi) keep
  have all (x : Nat) : x ∈ arrived xs i ↔ x ∈ f := by
    rw [here_iff good hi,solo]
    simp
  apply Classical.byContradiction
  intro none
  have old (x : Nat) : x ∈ arrived xs i ↔ ∃ g ∈ Path.state fs i, x ∈ g := by
    rw [← prior_iff good hi]
    constructor
    · intro hx
      exact Nat.lt_of_le_of_ne ((in_universe hi).mp hx) (fun eq => none ⟨x,hx,eq⟩)
    · intro before
      exact (in_universe hi).mpr (Nat.le_of_lt before)
  obtain ⟨g,hg,_⟩ := (old _).mp nonempty
  have size : (Path.state fs i).length ≤ 1 := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ j => exact single u ord obs refresh (Nat.lt_trans (Nat.lt_succ_self j) hi)
  have prior := at_most_one size hg
  apply no
  refine ⟨g,hg,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,xz⟩ := (old x).mp ((all x).mpr hx)
    rw [prior,List.mem_singleton] at hz
    exact hz ▸ xz
  · intro x hx
    exact (all x).mp ((old x).mpr ⟨g,hg,hx⟩)

/-- Every latest version in a newly published file also occurs in a
newly published file of every comparison schedule. -/
theorem forced {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp)
    {f : IDs} (hf : f ∈ Path.New (Path.state (output k xs obs) i)
      (Path.view (output k xs obs) i)) {x : Nat} (hx : x ∈ payload k f) :
    ∃ g ∈ Path.New (Path.state cmp i) (Path.view cmp i), x ∈ payload k g := by
  have good := (certified u ord obs).1
  obtain ⟨xf,live⟩ := mem_payload.mp hx
  have keep := (Path.mem_new.mp hf).1
  have sub := view_sub good hi f keep
  have all : arrived xs i ⊆ f := by
    intro y hy
    obtain ⟨g,hg,hyg⟩ := (here_iff good hi).mp hy
    rw [at_most_one (single u ord obs refresh hi) keep,List.mem_singleton] at hg
    exact hg ▸ hyg
  have global := earlier all live
  obtain ⟨z,hz,born⟩ := never_old u ord obs refresh hi hf
  have debt := last_arrival u ord refresh hi (sub xf) global hz
  rw [born] at debt
  obtain ⟨g,hg,xg⟩ := (here_iff cover hi).mp (sub xf)
  refine ⟨g,Path.mem_new.mpr ⟨hg,?_⟩,mem_payload.mpr ⟨xg,earlier (view_sub cover hi g hg) global⟩⟩
  rintro ⟨old,h,eq⟩
  exact Nat.not_lt_of_ge debt ((prior_iff cover hi).mpr ⟨old,h,eq.1 x xg⟩)

#print axioms one_key
#print axioms last_arrival
#print axioms single
#print axioms read_minimal
#print axioms forced
end Ticket.Dyadic.Latest
