import WholeRouting
import Latest

/-! Physical routing also holds for the path that removes every
completely stale surface. A materialized version that disappeared
cannot reappear in a later merge. -/
namespace Ticket.LSM.Surface
open Machine Machine.Raw Machine.Whole

structure Routed (k : Schema) (xs : List IDs) (cs : List Path.Frame) : Prop where
  valid : Raw.valid xs
  legal : Raw.Covers xs cs
  step : ∀ i, i < xs.length →
    Stage k (xs.take i).flatten (Path.state cs i) (get xs i) (Path.view cs i)
  files : ∀ i j, i ≤ j → j < xs.length → ∀ f ∈ Path.view cs i,
    OneTarget k (payload k f) (Path.view cs j)
  batches : ∀ i j, i ≤ j → j < xs.length → OneTarget k (get xs i) (Path.view cs j)

theorem routed {k : Schema} {xs : List IDs} {vs : List Path.Frame} (ord : Ordered k xs)
    (u : Raw.valid xs) (cert : Certified xs vs) : Routed k xs (project k xs vs) :=
  ⟨u,legal ord u cert,fun _ hi => stage ord u cert hi,
    fun _ _ le hj _ hf => no_split ord cert le hj hf,
    fun _ _ le hj => batch_whole ord cert le hj⟩

theorem Routed.nodup {k : Schema} {xs : List IDs} {cs : List Path.Frame} (ok : Routed k xs cs)
    {i : Nat} (hi : i < xs.length) : ((Path.view cs i).flatMap (payload k)).Nodup :=
  (ok.step i hi).nd

theorem Routed.realize {k : Schema} {xs : List IDs} {cs : List Path.Frame} (ok : Routed k xs cs)
    {i : Nat} (hi : i < xs.length) {g : IDs} (hg : g ∈ Path.New (Path.state cs i) (Path.view cs i))
    (x : Nat) : x ∈ payload k g ↔ Sources k (Path.state cs i) (get xs i) g x ∧
      Fresh k (arrived xs i) x := by
  rw [← Fractional.arrived_step hi]
  exact (ok.step i hi).realize hg x

def Present (k : Schema) (A : Path.Frame) (x : Nat) := ∃ f ∈ A, x ∈ payload k f

theorem Stage.origin {k : Schema} {u fresh : IDs} {A B : Path.Frame}
    (ok : Stage k u A fresh B) {x : Nat} (hit : Present k B x) :
    x ∈ fresh ∨ Present k A x := by
  obtain ⟨g,hg,xg⟩ := hit
  by_cases old : Path.Seen g A
  · obtain ⟨f,hf,e⟩ := old
    obtain ⟨mem,last⟩ := mem_payload.mp xg
    exact Or.inr ⟨f,hf,mem_payload.mpr ⟨e.1 x mem,earlier (fun _ h => e.2 _ h) last⟩⟩
  · have news := Path.mem_new.mpr ⟨hg,old⟩
    rcases ((ok.realize news x).mp xg).1 with ⟨_,current⟩|⟨f,hf,_,xf⟩
    · exact Or.inl current
    · exact Or.inr ⟨f,hf,xf⟩

theorem Routed.no_revival {k : Schema} {xs : List IDs} {cs : List Path.Frame}
    (ok : Routed k xs cs) {i j x : Nat} (le : i ≤ j) (hj : j < xs.length)
    (here : x ∈ arrived xs i) (later : Present k (Path.view cs j) x) :
    Present k (Path.view cs i) x := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    exact h.symm ▸ later
  | succ j ih =>
    by_cases same : i = j+1
    · exact same.symm ▸ later
    · rcases (ok.step (j+1) hj).origin later with newHere|previous
      · have old := (in_universe (show i < xs.length by omega)).mp here
        have arrived := (at_birth ok.valid hj x).mp newHere
        omega
      · exact ih (by omega) (by omega) previous

theorem changes {a b : Path.Frame} {cs ds : List Path.Frame}
    (save : Discard.Saves a b cs ds) {i : Nat} (hi : i < cs.length) :
    Path.New (Path.view (a::cs) i) (Path.view cs i) =
      Path.New (Path.view (b::ds) i) (Path.view ds i) := by
  induction save generalizing i with
  | nil => contradiction
  | cons new _ _ ih =>
    cases i with
    | zero => exact new
    | succ i =>
      simp only [Path.view_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem state_view (cs : List Path.Frame) (i : Nat) :
    Path.view ([]::cs) i = Path.state cs i := by
  cases i with
  | zero => rfl
  | succ i => exact Path.view_succ _ _ _

theorem selected (k : Schema) (xs : List IDs) (cs : List Path.Frame) (start j : Nat) :
    Path.view (Discard.scan k xs start cs) j ⊆ Path.view cs j := by
  induction cs generalizing start j with
  | nil => exact List.Subset.refl _
  | cons c cs ih =>
    rw [Discard.scan]
    cases j with
    | zero => exact List.filter_sublist.subset
    | succ j =>
      rw [Path.view_succ,Path.view_succ]
      exact ih (start+1) j

theorem prev_selected (k : Schema) (xs : List IDs) (cs : List Path.Frame) (i : Nat) :
    Path.state (Discard.collect k xs cs) i ⊆ Path.state cs i := by
  cases i with
  | zero => exact List.Subset.refl _
  | succ i => exact selected k xs cs 0 i

theorem trimmed {k : Schema} {xs : List IDs} {vs : List Path.Frame} (ord : Ordered k xs)
    (u : Raw.valid xs) (cert : Certified xs vs) :
    Routed k xs (Discard.collect k xs (project k xs vs)) := by
  let cs := project k xs vs
  let ds := Discard.collect k xs cs
  obtain ⟨law,save⟩ := Discard.safe ord u cert.legal
  have sub : ∀ i, Path.view ds i ⊆ Path.view cs i := fun i => selected k xs cs 0 i
  have physical := routed ord u cert
  refine ⟨u,law,?_,?_,?_⟩
  · intro i hi
    have inside : i < ds.length := by rw [← law.1]; exact hi
    have births := changes save inside
    rw [state_view,state_view] at births
    have raw := physical.step i hi
    refine ⟨state_full law hi,?_,?_,?_,raw.batch.restrict (sub i),?_⟩
    · rw [Fractional.arrived_step hi]
      exact view_full law hi
    · have frame := law.2 i inside
      have valid : Path.Unique (Path.view ds i) := by rw [Path.view_get inside]; exact frame.1
      have sets : ∀ f ∈ Path.view ds i, f.Nodup := by rw [Path.view_get inside]; exact frame.2.1
      exact payload_frame valid sets (fun _ hg _ hh _ xg xh =>
        payload_unique ord cert hi (sub _ hg) (sub _ hh) xg xh)
    · intro f hf
      exact (raw.single f (prev_selected k xs cs i hf)).restrict (sub i)
    · rw [births]
      exact raw.live
  · intro i j le hj f hf
    exact (physical.files i j le hj f (sub i hf)).restrict (sub j)
  · intro i j le hj
    exact (physical.batches i j le hj).restrict (sub j)

theorem latest {k : Schema} {xs : List IDs} (ord : Ordered k xs) (u : Raw.valid xs)
    (obs : Dyadic.Answers) : Routed k xs (Dyadic.Latest.output k xs obs) := by
  obtain ⟨vs,cert,eq⟩ := Whole.quick_lsm u k obs
  rw [Dyadic.Latest.output,eq]
  exact trimmed ord u cert

theorem quick {k : Schema} {xs : List IDs} (ord : Ordered k xs) (u : Raw.valid xs)
    (obs : Dyadic.Answers) : Routed k xs (Dyadic.Quick.projected k xs obs) := by
  obtain ⟨vs,cert,eq⟩ := Whole.quick_lsm u k obs
  rw [eq]
  exact routed ord u cert

theorem heaped {k : Schema} {xs : List IDs} (ord : Ordered k xs) (u : Raw.valid xs)
    (obs : Dyadic.Answers) : Routed k xs (Dyadic.Heaped.projected k xs obs) := by
  obtain ⟨vs,cert,eq⟩ := Whole.heaped_lsm u k obs
  rw [eq]
  exact routed ord u cert

theorem rational {k : Schema} {xs : List IDs} (ord : Ordered k xs) (u : Raw.valid xs)
    (p : Fractional.Tape) : Routed k xs (Stream.schedule k xs p) :=
  routed ord u (Whole.rational_path u (Stream.virtualPrice k xs p))

#print axioms routed
#print axioms Routed.no_revival
#print axioms Routed.realize
#print axioms trimmed
#print axioms latest
#print axioms quick
#print axioms heaped
#print axioms rational
end Ticket.LSM.Surface

