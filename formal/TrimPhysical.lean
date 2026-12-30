import TrimRoute
import DescriptorProbe

/-! Executable materialization for the changing-price program. This path
does not construct historical LSM images. It sends an action per query,
and refers only to selected physical sources for each new file. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Dyadic Changing LSM

structure Disk where
  table : Table
  pools : List Runs.Bucket
  files : List Descriptor.File

def diskStep (k : Schema) (i : Nat) (s : Disk) (b : IDs) (row : Nat → Nat) :=
  let a := refresh (some k) i s.table b row
  let us := ids a
  let ps := move (gridBefore i s.table b) (precision us i) i (fun x => lookup x a) s.pools b
  let v := view ps
  (Descriptor.action k us s.files b v,(⟨a,ps,Descriptor.next k us s.files v⟩ : Disk))

def deliver (k : Schema) (obs : Answers) (i : Nat) (s : Disk) : List IDs → List Descriptor.Action
  | [] => []
  | b::bs =>
    let z := diskStep k i s b (obs i)
    z.1 :: deliver k obs (i+1) z.2 bs

def tasks (k : Schema) (xs : List IDs) (obs : Answers) := deliver k obs 0 ⟨[],[],[]⟩ xs

def live (k : Schema) (xs : List IDs) (obs : Answers) :=
  Discard.collect k xs (run (some k) xs obs)

variable {xs : List IDs} {i : Nat} {k : Schema}

theorem deliver_eq (obs : Answers) (k : Schema) (ps : List Runs.Bucket)
    (ds : List Descriptor.File) {bs : List IDs} (eq : xs.drop i=bs) :
    deliver k obs i ⟨previous xs (observe (some k) xs obs) i,ps,ds⟩ bs =
      Descriptor.compileFrom k (xs.take i).flatten ds bs
        (feed xs (observe (some k) xs obs) i ps bs) := by
  induction bs generalizing i ps ds with
  | nil => rfl
  | cons b bs ih =>
    have hi : i<xs.length := by
      have h := congrArg List.length eq
      rw [List.length_drop,List.length_cons] at h
      omega
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at eq
    obtain ⟨rfl,tail⟩ := eq
    have key : ids (previous xs (observe (some k) xs obs) (i+1))=arrived xs i := by
      rw [previous,row_ids]
      rfl
    have ext : (xs.take i).flatten ++ xs[i]=arrived xs i := by
      rw [arrived,List.take_succ_eq_append_getElem hi,List.flatten_append]
      simp
    simp only [deliver,diskStep,refresh_eq hi,before_eq hi,read_value,key,feed,
      Descriptor.compileFrom,ext]
    exact congrArg (List.cons _) (ih _ _ tail)

theorem tasks_eq (u : valid xs) (k : Schema) (obs : Answers) :
    tasks k xs obs=Descriptor.compileFrom k [] [] xs (shadows k xs obs) := by
  rw [shadow_eq k u,← stream_eq u]
  exact deliver_eq obs k [] [] (List.drop_zero (l:=xs))

theorem projection_eq (u : valid xs) (k : Schema) (obs : Answers) :
    run (some k) xs obs=LSM.project k xs (shadows k xs obs) := by
  rw [lsm_eq u,shadow_eq _ u]
  rfl

theorem disk_ok (ord : LSM.Ordered k xs) (u : valid xs) (obs : Answers) :
    Descriptor.Reports k xs 0 [] (live k xs obs) (tasks k xs obs) := by
  rw [live,projection_eq u,tasks_eq u]
  exact Descriptor.reports ord u (aligned ord u obs).cert

theorem savings (ord : LSM.Ordered k xs) (u : valid xs) (obs : Answers) :
    Raw.Covers xs (live k xs obs) ∧
    Discard.Saves [] [] (live k xs obs) (run (some k) xs obs) := by
  rw [live,projection_eq u]
  exact Discard.safe ord u (aligned ord u obs).cert.legal

theorem charges (ord : LSM.Ordered k xs) (u : valid xs) (obs : Answers)
    {fee charge : Retirement.Tariff} (pay : Descriptor.Prices k xs fee charge) :
    let todo := tasks k xs obs
    let cs := live k xs obs
    Descriptor.probes todo = Path.reads cs ∧
    Descriptor.writes charge todo = Retirement.writesFrom fee 0 [] cs ∧
    Descriptor.input charge todo ≤ Descriptor.writes charge todo := by
  refine ⟨congrArg List.sum (disk_ok ord u obs).count,?_⟩
  have cert := (aligned ord u obs).cert
  obtain ⟨reads,writes⟩ := Descriptor.whole_fees ord u cert pay
  rw [live,projection_eq u,tasks_eq u,reads,writes]
  have route := Surface.trimmed ord u cert
  exact ⟨rfl,Nat.le_trans (Retirement.physical_le route fee) (Retirement.input_le route.legal fee)⟩

#print axioms tasks_eq
#print axioms disk_ok
#print axioms savings
#print axioms charges
end Ticket.Threshold.Pieces
