import Optimal
import InputIO

/-! Complete refresh remains exactly optimal with cold probes, minimum
file charges and source blocks. None of the old payloads is needed. -/
namespace Ticket.Dyadic.Latest
open Machine Machine.Raw Machine.Retirement LSM LSM.Discard LSM.Surface Continuum
noncomputable section

def minimum (j : Nat) (z : ℝ) := max j ⌈z⌉₊

theorem pack (j : Nat) {z : ℝ} {C : Path.Frame} (price : IDs → ℝ) (ne : C ≠ [])
    (le : z ≤ (C.map price).sum) :
    minimum j z ≤ (C.map fun g => minimum j (price g)).sum := by
  have fit (l : Path.Frame) : (l.map price).sum ≤
      (((l.map fun g => minimum j (price g)).sum : Nat) : ℝ) := by
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add]
      exact add_le_add ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))) ih
  refine max_le ?_ (Nat.ceil_le.mpr (le.trans (fit _)))
  cases C with
  | nil => contradiction
  | cons g cs =>
    rw [List.map_cons,List.sum_cons]
    exact Nat.le_trans (le_max_left _ _) (Nat.le_add_right _ _)

theorem new_only {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length)
    {f : IDs} (hf : f ∈ changed (output k xs obs) i) {x : Nat} (hx : x ∈ payload k f) :
    birth xs x = i := by
  have good := (certified u ord obs).1
  obtain ⟨xf,live⟩ := mem_payload.mp hx
  have keep := (Path.mem_new.mp hf).1
  have all : arrived xs i ⊆ f := by
    intro y hy
    obtain ⟨g,hg,hyg⟩ := (here_iff good hi).mp hy
    rw [at_most_one (single u ord obs refresh hi) keep,List.mem_singleton] at hg
    exact hg ▸ hyg
  have born := view_sub good hi f keep xf
  obtain ⟨z,hz,eq⟩ := never_old u ord obs refresh hi hf
  have ge := last_arrival u ord refresh hi born (earlier all live) hz
  exact Nat.le_antisymm ((in_universe hi).mp born) (eq ▸ ge : i ≤ birth xs x)

theorem nothing_to_scan {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) {i : Nat} (hi : i < xs.length) (old : Balance) :
    let cs := output k xs obs
    work (payload k) (Path.state cs i) (Path.view cs i) old = 0 := by
  have good := (certified u ord obs).1
  apply Path.sum_zero
  intro g hg
  apply Path.sum_zero
  intro f hf
  obtain ⟨mem,hits⟩ := List.mem_filter.mp hf
  obtain ⟨x,before,now⟩ := of_decide_eq_true hits
  have lt := (prior_iff good hi).mpr ⟨f,mem,(mem_payload.mp before).1⟩
  exact False.elim ((Nat.ne_of_lt lt) (new_only u ord obs refresh hi hg now))

theorem scans_null {rows : Rows} {cs : List Path.Frame} {prev : Path.Frame}
    (never : ∀ i, i < cs.length → ∀ old, work rows (Path.view (prev::cs) i)
      (Path.view cs i) old = 0) (fee : Tariff) (start : Nat) (old : Balance) :
    scans rows fee start prev old cs = 0 := by
  induction cs generalizing prev start old with
  | nil => rfl
  | cons c cs ih =>
    have zero : work rows prev c old = 0 := never 0 (Nat.zero_lt_succ _) old
    rw [scans,zero,Nat.zero_add]
    apply ih
    intro i hi
    simpa only [Path.view_succ] using never (i+1) (Nat.succ_lt_succ hi)

theorem free_input {k : Schema} {xs : List IDs} (u : valid xs) (ord : LSM.Ordered k xs)
    (obs : Answers) (refresh : Refreshes k xs) (fee : Tariff) :
    actual (payload k) fee (output k xs obs) = 0 := by
  apply scans_null
  intro i hi old
  rw [state_view]
  rw [← (certified u ord obs).1.1] at hi
  exact nothing_to_scan u ord obs refresh hi old

def size (k : Schema) (p : Fees) (i : Nat) (f : IDs) :=
  (f.map (bill (some k) p i f)).sum

theorem packs_step {k : Schema} {xs : List IDs} {p : Fees}
    (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers)
    (refresh : Refreshes k xs) (nonneg : Nonnegative xs p) (j : Nat)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) {i : Nat} (hi : i < xs.length) :
    let ours := output k xs obs
    ((changed ours i).map fun f => minimum j (size k p i f)).sum ≤
      ((changed cmp i).map fun f => minimum j (size k p i f)).sum := by
  let ours := output k xs obs
  obtain ⟨nd,sub,_⟩ := forced_versions u ord obs refresh hi cover
  have vol := less_volume nd sub (p:=p i)
    (fun x hx => nonneg i hi x (changed_sub cover hi hx))
  have current : (changed ours i).length ≤ 1 :=
    Nat.le_trans (List.length_filter_le _ _) (single u ord obs refresh hi)
  dsimp only
  by_cases empty : changed ours i = []
  · rw [empty]; exact Nat.zero_le _
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ empty
  have one := at_most_one current hf
  have someFile : changed cmp i ≠ [] := by
    obtain ⟨_,_,hx⟩ := active u ord hi (Path.mem_new.mp hf).1
    obtain ⟨g,hg,_⟩ := forced u ord obs refresh hi cover hf hx
    exact List.ne_nil_of_mem hg
  unfold charged at vol
  rw [← flatten_fee,← flatten_fee,one,List.map_cons,List.sum_cons] at vol
  rw [one,List.map_cons,List.sum_cons]
  simp only [List.map_nil,List.sum_nil,add_zero] at vol ⊢
  exact pack j (size k p i) someFile vol

theorem packs_from {k : Schema} {xs : List IDs} {p : Fees}
    (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers)
    (refresh : Refreshes k xs) (nonneg : Nonnegative xs p) (j : Nat)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp)
    {i n : Nat} (span : i+n = xs.length) :
    let ours := output k xs obs
    Blocks.writesFrom (minimum j) (some k) p i (Path.state ours i) (ours.drop i) ≤
      Blocks.writesFrom (minimum j) (some k) p i (Path.state cmp i) (cmp.drop i) := by
  let ours := output k xs obs
  have left : xs.length = ours.length := (certified u ord obs).1.1
  have right := cover.1
  induction n generalizing i with
  | zero =>
    have a : ours.drop i = [] := List.drop_of_length_le (by omega)
    have b : cmp.drop i = [] := List.drop_of_length_le (by omega)
    dsimp only
    rw [a,b]; exact Nat.le_refl _
  | succ n ih =>
    have hi : i < xs.length := by omega
    have paid := ih (i:=i+1) (by omega)
    have a := step_drop (cs:=ours) (i:=i) (by omega)
    have b := step_drop (cs:=cmp) (i:=i) (by omega)
    dsimp only
    rw [a,b,Blocks.writesFrom,Blocks.writesFrom]
    exact Nat.add_le_add (packs_step u ord obs refresh nonneg j cover hi) paid

theorem optimal_io {k : Schema} {xs : List IDs} {p : Fees}
    (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers)
    (refresh : Refreshes k xs) (nonneg : Nonnegative xs p) (j : Nat) :
    let cs := output k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      io (payload k) (minimum j) (some k) p cs ≤ Blocks.cost (minimum j) (some k) p cmp := by
  refine ⟨(certified u ord obs).1,?_⟩
  intro cmp cover
  obtain ⟨_,reads⟩ := optimal_from u ord obs refresh nonneg cover (Nat.zero_add xs.length)
  have writes := packs_from u ord obs refresh nonneg j cover (Nat.zero_add xs.length)
  simp only [List.drop_zero,Path.state] at reads writes
  rw [io,free_input u ord obs refresh,Nat.add_zero]
  exact Nat.add_le_add writes reads

#print axioms new_only
#print axioms free_input
#print axioms packs_step
#print axioms optimal_io
end
end Ticket.Dyadic.Latest
