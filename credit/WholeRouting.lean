import WholeSurface

/-! Routing of surviving physical payloads. An old physical file can
lose stale records. No two later physical files receive different rows
of its payload. This holds across any number of input steps. -/
namespace Ticket.LSM.Surface
open Machine Machine.Raw Machine.Whole

def Touches (k : Schema) (source g : IDs) := ∃ x ∈ source, x ∈ payload k g

def OneTarget (k : Schema) (source : IDs) (B : Path.Frame) :=
  ∀ g ∈ B, ∀ h ∈ B, Touches k source g → Touches k source h → g = h

theorem OneTarget.sub {k : Schema} {source part : IDs} {B : Path.Frame}
    (only : OneTarget k source B) (small : part ⊆ source) : OneTarget k part B := by
  rintro g hg h hh ⟨x,hx,xg⟩ ⟨y,hy,yh⟩
  exact only _ hg _ hh ⟨x,small hx,xg⟩ ⟨y,small hy,yh⟩

theorem OneTarget.restrict {k : Schema} {source : IDs} {A B : Path.Frame}
    (only : OneTarget k source B) (small : A ⊆ B) : OneTarget k source A :=
  fun g hg h hh => only g (small hg) h (small hh)

theorem single {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (cert : Certified xs vs) {j : Nat} (hj : j < xs.length)
    {part f : IDs} (target : Destination part (Path.view vs j) f) :
    OneTarget k part (Path.view (project k xs vs) j) := by
  rintro g hg h hh ⟨x,hx,xg⟩ ⟨y,hy,yh⟩
  obtain ⟨s,hs,sub,only⟩ := anchor ord cert hj hh
  have eq := target.2.2 s hs y hy (sub yh)
  subst s
  exact only g hg x (target.2.1 hx) xg

theorem no_split {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (cert : Certified xs vs) {i j : Nat} (le : i ≤ j)
    (hj : j < xs.length) {f : IDs} (hf : f ∈ Path.view (project k xs vs) i) :
    OneTarget k (payload k f) (Path.view (project k xs vs) j) := by
  have ji : j < vs.length := by rw [← cert.legal.1]; exact hj
  have ii : i < vs.length := by omega
  obtain ⟨g,hg,sub,_⟩ := anchor ord cert (Nat.lt_of_le_of_lt le hj) hf
  rw [Path.view_get ii] at hg
  obtain ⟨h,target,_⟩ := cert.old le ji hg
  have final : Destination g (Path.view vs j) h := by rw [Path.view_get ji]; exact target
  exact (single ord cert hj final).sub sub

theorem batch_whole {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (cert : Certified xs vs) {i j : Nat} (le : i ≤ j)
    (hj : j < xs.length) :
    OneTarget k (get xs i) (Path.view (project k xs vs) j) := by
  have ji : j < vs.length := by rw [← cert.legal.1]; exact hj
  by_cases nil : get xs i = []
  · rw [nil]
    rintro _ _ _ _ ⟨x,hx,_⟩
    contradiction
  · obtain ⟨h,target⟩ := cert.batch le ji nil
    have final : Destination (get xs i) (Path.view vs j) h :=
      by rw [Path.view_get ji]; exact target
    exact single ord cert hj final

def Full (u : IDs) (C : Path.Frame) := ∀ x, x ∈ u ↔ ∃ f ∈ C, x ∈ f

theorem Full.sub {u : IDs} {C : Path.Frame} (ok : Full u C) {f : IDs}
    (hf : f ∈ C) : f ⊆ u := fun _ hx => (ok _).mpr ⟨f,hf,hx⟩

theorem Full.present {k : Schema} {u : IDs} {C : Path.Frame} (ok : Full u C)
    {x : Nat} (here : x ∈ u) (live : Fresh k u x) : ∃ f ∈ C, x ∈ payload k f := by
  obtain ⟨f,hf,xf⟩ := (ok x).mp here
  exact ⟨f,hf,mem_payload.mpr ⟨xf,earlier (ok.sub hf) live⟩⟩

theorem view_full {xs : List IDs} {cs : List Path.Frame} (ok : Raw.Covers xs cs)
    {i : Nat} (hi : i < xs.length) : Full (arrived xs i) (Path.view cs i) := by
  have h : i < cs.length := by rw [← ok.1]; exact hi
  rw [Path.view_get h]
  exact (ok.2 i h).2.2

theorem state_full {xs : List IDs} {cs : List Path.Frame} (ok : Raw.Covers xs cs)
    {i : Nat} (hi : i < xs.length) : Full ((xs.take i).flatten) (Path.state cs i) := by
  cases i with
  | zero => simp [Full,Path.state]
  | succ i => exact view_full ok (i:=i) (by omega)

theorem newly_live {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (cert : Certified xs vs) {i : Nat} (hi : i < xs.length)
    {g : IDs} (hg : g ∈ Path.New (Path.state (project k xs vs) i)
       (Path.view (project k xs vs) i)) :
    ∀ x ∈ payload k g, Fresh k (arrived xs i) x := by
  obtain ⟨f,hf,rfl⟩ := (snapshot cert hi).birth g hg
  intro x hx
  obtain ⟨here,latest⟩ := mem_payload.mp hx
  have sub := (view_full cert.legal hi).sub hf
  exact (fresh_image ord (arrived_sub xs i) sub here latest).2

/-- The full payload of each contributing old file is an input, and if
any part of the new batch contributes we use the entire batch. -/
def Sources (k : Schema) (A : Path.Frame) (fresh g : IDs) (x : Nat) :=
  (Touches k fresh g ∧ x ∈ fresh) ∨
  ∃ f ∈ A, Touches k (payload k f) g ∧ x ∈ payload k f

structure Stage (k : Schema) (u : IDs) (A : Path.Frame) (fresh : IDs) (B : Path.Frame) : Prop where
  old : Full u A
  now : Full (u ++ fresh) B
  nd : (B.flatMap (payload k)).Nodup
  single : ∀ f ∈ A, OneTarget k (payload k f) B
  batch : OneTarget k fresh B
  live : ∀ g ∈ Path.New A B, ∀ x ∈ payload k g, Fresh k (u ++ fresh) x

theorem Stage.realize {k : Schema} {u fresh : IDs} {A B : Path.Frame}
    (ok : Stage k u A fresh B) {g : IDs} (hg : g ∈ Path.New A B) (x : Nat) :
    x ∈ payload k g ↔ Sources k A fresh g x ∧ Fresh k (u ++ fresh) x := by
  have here := (Path.mem_new.mp hg).1
  constructor
  · intro mem
    have latest := ok.live g hg x mem
    have known := ok.now.sub here (mem_payload.mp mem).1
    refine ⟨?_,latest⟩
    rcases List.mem_append.mp known with past|current
    · obtain ⟨f,hf,xf⟩ := ok.old.present past
        (earlier (fun _ hx => List.mem_append_left _ hx) latest)
      exact Or.inr ⟨f,hf,⟨x,xf,mem⟩,xf⟩
    · exact Or.inl ⟨⟨x,current,mem⟩,current⟩
  · rintro ⟨source,latest⟩
    rcases source with ⟨touch,freshX⟩|⟨f,hf,touch,xf⟩
    · obtain ⟨h,hh,xh⟩ := ok.now.present (List.mem_append_right _ freshX) latest
      have same := ok.batch h hh g here ⟨x,freshX,xh⟩ touch
      exact same ▸ xh
    · have old := ok.old.sub hf (mem_payload.mp xf).1
      obtain ⟨h,hh,xh⟩ := ok.now.present (List.mem_append_left _ old) latest
      have same := ok.single f hf h hh g here ⟨x,xf,xh⟩ touch
      exact same ▸ xh

theorem legal {k : Schema} {xs : List IDs} {vs : List Path.Frame} (ord : Ordered k xs)
    (u : Raw.valid xs) (cert : Certified xs vs) : Raw.Covers xs (project k xs vs) :=
  (projection ord u (p:=fun _ _ => 0) (by intro x i j hx ij hi; exact Nat.le_refl _) cert.legal).1

theorem stage {k : Schema} {xs : List IDs} {vs : List Path.Frame} (ord : Ordered k xs)
    (u : Raw.valid xs) (cert : Certified xs vs) {i : Nat} (hi : i < xs.length) :
    let cs := project k xs vs
    Stage k (xs.take i).flatten (Path.state cs i) (get xs i) (Path.view cs i) := by
  have ok := legal ord u cert
  refine ⟨state_full ok hi,?_,payload_nodup ord u cert hi,?_,batch_whole ord cert (Nat.le_refl i) hi,?_⟩
  · rw [Fractional.arrived_step hi]; exact view_full ok hi
  · cases i with
    | zero => intro f hf; contradiction
    | succ i => exact fun _ hf => no_split ord cert (Nat.le_succ _) hi hf
  · rw [Fractional.arrived_step hi]
    exact fun _ hg => newly_live ord cert hi hg

#print axioms no_split
#print axioms batch_whole
#print axioms newly_live
#print axioms Stage.realize
#print axioms stage
end Ticket.LSM.Surface

