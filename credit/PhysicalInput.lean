import Retirement

/-! Each new target may request a full scan of each old file sharing
any surviving payload. Even a naive sum over all targets bills each
old file at most once, and only at its retirement. -/
namespace Ticket.Machine.Retirement
open LSM.Surface

abbrev Rows := IDs → IDs
def Hit (rows : Rows) (f g : IDs) := ∃ x ∈ rows f, x ∈ rows g
instance (rows : Rows) (f g : IDs) : Decidable (Hit rows f g) := by
  unfold Hit
  infer_instance

def sources (rows : Rows) (A : Path.Frame) (g : IDs) :=
  A.filter (fun f => decide (Hit rows f g))

def work (rows : Rows) (A B : Path.Frame) (old : Balance) :=
  ((Path.New A B).map (fun g => ((sources rows A g).map old).sum)).sum

def scans (rows : Rows) (fee : Tariff) (i : Nat) (prev : Path.Frame) (old : Balance) :
    List Path.Frame → Nat
  | [] => 0
  | c::cs => work rows prev c old + scans rows fee (i+1) c (update fee i prev c old) cs

def actual (rows : IDs → IDs) (fee : Tariff) (cs : List Path.Frame) : Nat :=
  scans rows fee 0 [] initial cs

def Equivalent (rows : Rows) := ∀ f g, Path.Same f g → rows f ⊆ rows g

def Single (rows : Rows) (A B : Path.Frame) :=
  ∀ f ∈ A, ∀ g ∈ B, ∀ h ∈ B, Hit rows f g → Hit rows f h → g = h

theorem physical_rows (k : LSM.Schema) : Equivalent (payload k) := by
  intro f g same x hx
  obtain ⟨mem,last⟩ := mem_payload.mp hx
  exact mem_payload.mpr ⟨same.1 x mem,LSM.earlier (fun _ h => same.2 _ h) last⟩

theorem source_retires {rows : Rows} {A B : Path.Frame} (eq : Equivalent rows)
    (one : Single rows A B) {g f : IDs} (hg : g ∈ Path.New A B)
    (hf : f ∈ sources rows A g) : f ∈ Path.New B A := by
  obtain ⟨old,used⟩ := List.mem_filter.mp hf
  have share := of_decide_eq_true used
  obtain ⟨now,newHere⟩ := Path.mem_new.mp hg
  refine Path.mem_new.mpr ⟨old,?_⟩
  rintro ⟨h,hh,same⟩
  have via : Hit rows f h := by
    obtain ⟨x,xf,_⟩ := share
    exact ⟨x,xf,eq f h same xf⟩
  have sameTarget := one f old g now h hh share via
  subst h
  exact newHere ⟨f,old,same.symm⟩

theorem filter_price (A : Path.Frame) (test : IDs → Bool) (old : Balance) :
    ((A.filter test).map old).sum =
      (A.map (fun f => if test f then old f else 0)).sum := by
  induction A with
  | nil => rfl
  | cons f fs ih =>
    rw [List.filter_cons]
    split <;> simp [*,ih]

theorem row_price {rows : Rows} {A B : Path.Frame} (eq : Equivalent rows)
    (one : Single rows A B) (ok : Path.Unique B) (old : Balance) {f : IDs} (hf : f ∈ A) :
    ((Path.New A B).map (fun g => if Hit rows f g then old f else 0)).sum ≤
      if ¬Path.Seen f B then old f else 0 := by
  by_cases any : ∃ g ∈ Path.New A B, Hit rows f g
  · obtain ⟨g,hg,hit⟩ := any
    have used : f ∈ sources rows A g := List.mem_filter.mpr ⟨hf,decide_eq_true hit⟩
    have out := (Path.mem_new.mp (source_retires eq one hg used)).2
    rw [if_pos out]
    have inside : Path.Seen g (Path.New A B) := ⟨g,hg,Path.Same.refl _⟩
    have unique : Path.Unique (Path.New A B) := List.Pairwise.filter _ ok
    have total := Path.row_total g _ (old f) unique
    rw [if_pos inside] at total
    apply Nat.le_trans _ (Nat.le_of_eq total)
    apply Machine.total_mono
    intro h hh
    by_cases both : Hit rows f h
    · have same := one f hf g (Path.mem_new.mp hg).1 h (Path.mem_new.mp hh).1 hit both
      have sem : Path.Same g h := by rw [same]; exact Path.Same.refl _
      simp only [if_pos both,if_pos sem,Nat.le_refl]
    · simp [both]
  · apply Nat.le_trans (Nat.le_of_eq (Path.sum_zero _ _ ?_)) (Nat.zero_le _)
    intro g hg
    exact if_neg (fun hit => any ⟨g,hg,hit⟩)

theorem work_le {rows : Rows} {A B : Path.Frame} (eq : Equivalent rows)
    (one : Single rows A B) (ok : Path.Unique B) (old : Balance) :
    work rows A B old ≤ ((Path.New B A).map old).sum := by
  have transpose := Path.exchange (Path.New A B) A
    (fun g f => if Hit rows f g then old f else 0)
  have start : work rows A B old =
      ((Path.New A B).map (fun g => (A.map (fun f => if Hit rows f g then old f else 0)).sum)).sum := by
    apply Path.sum_same
    intro g _
    simp only [sources,filter_price,decide_eq_true_eq]
  rw [start,transpose,show Path.New B A = A.filter (fun f => decide (¬Path.Seen f B)) by rfl,
    filter_price]
  simp only [decide_eq_true_eq]
  exact Machine.total_mono (fun _ hf => row_price eq one ok old hf)

theorem scan_le {rows : Rows} {prev : Path.Frame} {cs : List Path.Frame} (eq : Equivalent rows)
    (events : ∀ i, i < cs.length →
      Single rows (Path.view (prev::cs) i) (Path.view cs i) ∧ Path.Unique (Path.view cs i))
    (fee : Tariff) (i : Nat) (old : Balance) :
    scans rows fee i prev old cs ≤ inputFrom fee i prev old cs := by
  induction cs generalizing prev i old with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    obtain ⟨one,ok⟩ := events 0 (Nat.zero_lt_succ _)
    have tail : ∀ j, j < cs.length →
        Single rows (Path.view (c::cs) j) (Path.view cs j) ∧ Path.Unique (Path.view cs j) := by
      intro j hj
      simpa only [Path.view_succ] using events (j+1) (Nat.succ_lt_succ hj)
    rw [scans,inputFrom]
    exact Nat.add_le_add (work_le eq one ok old) (ih tail _ _)

theorem actual_le {rows : Rows} {xs : List IDs} {cs : List Path.Frame} (eq : Equivalent rows)
    (legal : Raw.Covers xs cs)
    (events : ∀ i, i < xs.length → Single rows (Path.state cs i) (Path.view cs i))
    (fee : Tariff) : actual rows fee cs ≤ input fee cs := by
  apply scan_le eq
  intro i hi
  rw [state_view]
  refine ⟨events i (by rw [legal.1]; exact hi),?_⟩
  rw [Path.view_get hi]
  exact (legal.2 i hi).1

theorem physical_le {k : LSM.Schema} {xs : List IDs} {cs : List Path.Frame}
    (ok : Routed k xs cs) (fee : Tariff) :
    actual (payload k) fee cs ≤ input fee cs :=
  actual_le (physical_rows k) ok.legal (fun i hi => (ok.step i hi).single) fee

theorem raw_le {xs : List IDs} {cs : List Path.Frame} (ok : Whole.Certified xs cs)
    (fee : Tariff) : actual id fee cs ≤ input fee cs := by
  apply actual_le (fun f g e x hx => e.1 x hx) ok.legal
  intro i hi
  have here : i < cs.length := by rw [← ok.legal.1]; exact hi
  cases i with
  | zero => intro f hf; contradiction
  | succ i =>
    have prior : i < cs.length := by omega
    rw [Path.state,Path.view_get prior,Path.view_get here]
    rintro f hf g hg h hh ⟨x,xf,xg⟩ ⟨y,yf,yh⟩
    obtain ⟨dest,whereTo,_⟩ := ok.old (Nat.le_succ i) here hf
    exact (whereTo.2.2 g hg x xf xg).trans (whereTo.2.2 h hh y yf yh).symm

#print axioms source_retires
#print axioms work_le
#print axioms physical_le
#print axioms raw_le
end Ticket.Machine.Retirement

