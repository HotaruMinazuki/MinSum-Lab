import Grid

/-! From a finite list of actual incoming batches to step and tick data.
IDs are version identities. A raw input is well formed precisely when
the flattened list has no repetitions. There need not be any upper bound
on the integer value of an identifier. A missing ID is born at the end. -/
namespace Ticket.Machine.Raw

def get (ins : List IDs) (i : Nat) : IDs := ins[i]?.getD []

def birth : List IDs → Nat → Nat
  | [], _ => 0
  | batch::later, x => if x ∈ batch then 0 else birth later x + 1

def valid (ins : List IDs) := ins.flatten.Nodup

def arrived (ins : List IDs) (i : Nat) := (ins.take (i+1)).flatten

theorem get_zero (batch : IDs) (later : List IDs) : get (batch::later) 0 = batch := rfl

theorem get_succ (batch : IDs) (later : List IDs) (i : Nat) :
    get (batch::later) (i+1) = get later i := by simp [get]

theorem get_mem {ins : List IDs} {i x : Nat} (h : x ∈ get ins i) :
    x ∈ ins.flatten := by
  induction ins generalizing i with
  | nil => simp [get] at h
  | cons b bs ih =>
    rw [List.flatten_cons]
    cases i with
    | zero => exact List.mem_append_left _ h
    | succ i =>
      rw [get_succ] at h
      exact List.mem_append_right _ (ih h)

theorem birth_absent {ins : List IDs} {x : Nat} (absent : x ∉ ins.flatten) :
    birth ins x = ins.length := by
  induction ins with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons,List.mem_append,not_or] at absent
    rw [birth,if_neg absent.1,ih absent.2,List.length_cons]

theorem in_universe {ins : List IDs} {x i : Nat} (inside : i < ins.length) :
    x ∈ arrived ins i ↔ birth ins x ≤ i := by
  induction ins generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    cases i with
    | zero => by_cases yes : x ∈ b <;> simp [yes,arrived,birth]
    | succ i =>
      have past := ih (i:=i) (by simpa using inside)
      unfold arrived at past ⊢
      rw [List.take_succ_cons,List.flatten_cons,List.mem_append,past,birth]
      by_cases yes : x ∈ b <;> simp [yes]

theorem get_nodup {ins : List IDs} (unique : valid ins) (i : Nat) :
    (get ins i).Nodup := by
  induction ins generalizing i with
  | nil => simp [get]
  | cons b bs ih =>
    unfold valid at unique
    rw [List.flatten_cons] at unique
    obtain ⟨head,tail,_⟩ := List.pairwise_append.mp unique
    cases i with
    | zero => exact head
    | succ i =>
      rw [get_succ]
      exact ih tail i

theorem at_birth {ins : List IDs} (unique : valid ins)
    {i : Nat} (inside : i < ins.length) (x : Nat) :
    x ∈ get ins i ↔ birth ins x = i := by
  induction ins generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    unfold valid at unique
    rw [List.flatten_cons] at unique
    obtain ⟨_,tail,separate⟩ := List.pairwise_append.mp unique
    cases i with
    | zero =>
      rw [get_zero,birth]
      by_cases yes : x ∈ b <;> simp [yes]
    | succ i =>
      rw [get_succ,birth]
      by_cases yes : x ∈ b
      · have no : x ∉ get bs i := fun hit => separate x yes x (get_mem hit) rfl
        simp [yes,no]
      · simp only [yes,if_false,Nat.succ.injEq]
        exact ih tail (by simpa using inside)

theorem count_once {xs : IDs} (nd : xs.Nodup) (x : Nat) :
    xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨none,rest⟩ := List.nodup_cons.mp nd
    by_cases same : x=y
    · subst y
      simp [List.count_eq_zero.mpr none]
    · simp [List.count_cons,same,Ne.symm same,ih rest]

theorem arrival_count {ins : List IDs} (unique : valid ins) {i : Nat}
    (inside : i < ins.length) (x : Nat) :
    (get ins i).count x = if birth ins x = i then 1 else 0 := by
  rw [count_once (get_nodup unique i) x]
  simp only [at_birth unique inside x]

def fixed (ins : List IDs) (weight : Nat → Nat) : Path.Input :=
  Path.Input.fixed ins.length (birth ins) weight

def Falling (ins : List IDs) (price : Nat → Nat → Nat) :=
  ∀ {x i j}, x ∈ arrived ins i → i ≤ j → j < ins.length → price j x ≤ price i x

def dynamic (ins : List IDs) (price : Nat → Nat → Nat) (fall : Falling ins price) :
    Path.Input where
  steps := ins.length
  born := birth ins
  price := price
  falling := by
    intro x i j existsAt order inside
    exact fall ((in_universe (by omega)).mpr existsAt) order inside

theorem fixed_batches {ins : List IDs} {weight : Nat → Nat}
    (unique : valid ins) : Batches (fixed ins weight) (get ins) :=
  fun _ inside x => arrival_count unique inside x

theorem dynamic_batches {ins : List IDs} {price : Nat → Nat → Nat} {fall : Falling ins price}
    (unique : valid ins) : Batches (dynamic ins price fall) (get ins) :=
  fun _ inside x => arrival_count unique inside x

def Covers (ins : List IDs) (frames : List Path.Frame) :=
  ins.length = frames.length ∧
  ∀ i, ∀ h : i < frames.length,
    Path.Unique frames[i] ∧ (∀ f ∈ frames[i], f.Nodup) ∧
    (∀ x, x ∈ arrived ins i ↔ ∃ f ∈ frames[i], x ∈ f)

theorem original_iff {p : Path.Input} {ins : List IDs} {frames : List Path.Frame}
    (steps : p.steps = ins.length) (born : p.born = birth ins) :
    Path.Original p frames ↔ Covers ins frames := by
  rw [Path.original_iff,steps]
  constructor
  · rintro ⟨len,full⟩
    refine ⟨len,?_⟩
    intro i hi
    obtain ⟨unique,sets,cov⟩ := full i hi
    refine ⟨unique,sets,?_⟩
    intro x
    rw [in_universe (by omega),← born]
    exact cov x
  · rintro ⟨len,full⟩
    refine ⟨len,?_⟩
    intro i hi
    obtain ⟨unique,sets,cov⟩ := full i hi
    refine ⟨unique,sets,?_⟩
    intro x
    rw [born,← in_universe (by omega)]
    exact cov x

theorem fixed_original {ins : List IDs} {weight : Nat → Nat} {frames : List Path.Frame} :
    Path.Original (fixed ins weight) frames ↔ Covers ins frames := original_iff rfl rfl

theorem dynamic_original {ins : List IDs} {price : Nat → Nat → Nat}
    {fall : Falling ins price} {frames : List Path.Frame} :
    Path.Original (dynamic ins price fall) frames ↔ Covers ins frames := original_iff rfl rfl

theorem scaled_batches {ins : List IDs} {p : Path.Input} {q : Nat}
    (ok : Batches p (get ins)) : Batches (p.scaled q) (get ins) := ok

theorem raw_grid {ins : List IDs} {price : Nat → Nat → Nat}
    {fall : Falling ins price} {q : Nat} (pos : 0 < q) (unique : valid ins)
    {t : Nat} (inside : t < ins.length*q) :
    Arrival ((dynamic ins price fall).grid q pos) t (expand q (get ins) t) :=
  grid_input pos (dynamic_batches unique) t inside

theorem fixed_grid {ins : List IDs} {weight : Nat → Nat} {q : Nat}
    (pos : 0 < q) (unique : valid ins) {t : Nat} (inside : t < ins.length*q) :
    Arrival ((fixed ins weight).grid q pos) t (expand q (get ins) t) :=
  grid_input pos (fixed_batches unique) t inside

theorem dynamic_columns {ins : List IDs} {price : Nat → Nat → Nat}
    {fall : Falling ins price} {q : Nat} (pos : 0 < q)
    {frames : List Path.Frame} (good : Covers ins frames) :
    Cover ((dynamic ins price fall).grid q pos) (Path.columns q frames) ∧
    cost ((dynamic ins price fall).grid q pos) (Path.columns q frames) =
      Path.build (dynamic ins price fall) frames + Path.reads frames*q :=
  Path.grid_bridge pos (dynamic_original.mpr good)

theorem fixed_columns {ins : List IDs} {weight : Nat → Nat}
    {frames : List Path.Frame} (good : Covers ins frames) :
    Cover ((fixed ins weight).grid 1 (by decide)) (Path.columns 1 frames) ∧
    cost ((fixed ins weight).grid 1 (by decide)) (Path.columns 1 frames) =
      Path.build (fixed ins weight) frames + Path.reads frames :=
  Path.unit_bridge (fixed_original.mpr good)

#print axioms Ticket.Machine.Raw.birth_absent
#print axioms Ticket.Machine.Raw.in_universe
#print axioms Ticket.Machine.Raw.at_birth
#print axioms Ticket.Machine.Raw.arrival_count
#print axioms Ticket.Machine.Raw.fixed_batches
#print axioms Ticket.Machine.Raw.dynamic_batches
#print axioms Ticket.Machine.Raw.original_iff
#print axioms Ticket.Machine.Raw.fixed_grid
#print axioms Ticket.Machine.Raw.raw_grid
#print axioms Ticket.Machine.Raw.fixed_columns
#print axioms Ticket.Machine.Raw.dynamic_columns
end Ticket.Machine.Raw

