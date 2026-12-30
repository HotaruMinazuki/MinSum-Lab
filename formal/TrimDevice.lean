import TrimCache

/-! Single-step interface. No reference to the full price function,
full batch list, final precision or stop time in 'issue'. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Dyadic Changing Runs

abbrev Versioning := Option LSM.Schema

structure Device where
  table : Table
  pools : List Bucket
  slots : List LSM.Slot

def start : Device := ⟨[],[],[]⟩

def emit (k : Versioning) (a : Table) (ps : List Bucket) (slots : List LSM.Slot) :
    Path.Frame × Device :=
  match k with
  | none => (view ps,⟨a,ps,slots⟩)
  | some s =>
    let next := LSM.evolve s (ids a) slots (view ps)
    (LSM.display next,⟨a,ps,next⟩)

def issue (k : Versioning) (i : Nat) (c : Device) (b : IDs) (row : Nat → Nat) :=
  let a := refresh k i c.table b row
  let ps := move (gridBefore i c.table b) (precision (ids a) i) i (fun x => lookup x a) c.pools b
  emit k a ps c.slots

def driveRows (k : Versioning) (obs : Answers) (i : Nat) (c : Device) : List IDs → List Path.Frame
  | [] => []
  | b::bs =>
    let now := issue k i c b (obs i)
    now.1 :: driveRows k obs (i+1) now.2 bs

def run (k : Versioning) (xs : List IDs) (obs : Answers) :=
  driveRows k obs 0 start xs

def report (k : Versioning) (xs : List IDs) (i : Nat) (slots : List LSM.Slot) (frames : List Path.Frame) :=
  match k with
  | none => frames
  | some s => LSM.projectFrom s xs i slots frames

variable {xs : List IDs} {i : Nat}

theorem issue_eq (hi : i<xs.length) (obs : Answers) (k : Versioning)
    (ps : List Bucket) (r : List LSM.Slot) :
    issue k i ⟨previous xs (observe k xs obs) i,ps,r⟩ xs[i] (obs i) =
      emit k (previous xs (observe k xs obs) (i+1)) (step xs (observe k xs obs) i ps xs[i]) r := by
  simp only [issue,refresh_eq hi,before_eq hi,read_value]
  rw [show ids (previous xs (observe k xs obs) (i+1))=arrived xs i by rw [previous,row_ids]; rfl]
  rfl

theorem rows_eq (obs : Answers) (k : Versioning) (ps : List Bucket) (r : List LSM.Slot)
    {bs : List IDs} (eq : xs.drop i=bs) :
    driveRows k obs i ⟨previous xs (observe k xs obs) i,ps,r⟩ bs =
      report k xs i r (feed xs (observe k xs obs) i ps bs) := by
  induction bs generalizing i ps r with
  | nil => cases k <;> rfl
  | cons b bs ih =>
    have hi : i<xs.length := by
      have h := congrArg List.length eq
      rw [List.length_drop,List.length_cons] at h
      omega
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at eq
    obtain ⟨rfl,tail⟩ := eq
    simp only [driveRows,issue_eq hi,feed]
    have key : ids (previous xs (observe k xs obs) (i+1))=arrived xs i := by
      rw [previous,row_ids]
      rfl
    cases k with
    | none => exact congrArg (List.cons _) (ih _ _ tail)
    | some s =>
      simp only [emit,key,report,LSM.projectFrom]
      exact congrArg (List.cons _) (ih _ _ tail)

theorem run_eq {xs : List IDs} (u : valid xs) (obs : Answers) (k : Versioning) :
    run k xs obs = report k xs 0 [] (meter xs (observe k xs obs)) := by
  rw [← stream_eq u]
  exact rows_eq obs k [] [] (List.drop_zero (l:=xs))

theorem fixed_eq {xs : List IDs} (u : valid xs) (obs : Answers) :
    run none xs obs=priced xs obs := run_eq u obs none

theorem lsm_eq {xs : List IDs} (u : valid xs) (obs : Answers) (s : LSM.Schema) :
    run (some s) xs obs=Changing.plan s xs obs := run_eq u obs (some s)

#print axioms issue_eq
#print axioms rows_eq
#print axioms run_eq
#print axioms fixed_eq
#print axioms lsm_eq
end Ticket.Threshold.Pieces
