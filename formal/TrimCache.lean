import TrimStream

/-! A finite price table. A step takes the current batch and one row
of observations. The table stores just the last upper bound for each ID. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Dyadic Changing Runs

abbrev Table := List (Nat × Nat)
def storeRow (us : IDs) (f : Nat → Nat) : Table := us.map fun x => (x,f x)
def ids (a : Table) := a.map Prod.fst
def lookup (x : Nat) : Table → Nat
  | [] => 1
  | (y,w)::ys => if x=y then w else lookup x ys

def precision (us : IDs) (i : Nat) := 2 ^ ((10*(us.length+1)*(i+1)*(i+2)).log2+1)

def readings (k : Option LSM.Schema) (us : IDs) (f : Nat → Nat) (x : Nat) :=
  match k with
  | none => f x
  | some s => if LSM.Fresh s us x then f x else 0

def observe (k : Option LSM.Schema) (xs : List IDs) (obs : Answers) :=
  match k with
  | none => visible xs obs
  | some s => masked s xs obs

def gridBefore (i : Nat) (a : Table) (b : IDs) :=
  if i=0 then precision (ids a ++ b) i else precision (ids a) (i-1)

def refresh (k : Option LSM.Schema) (i : Nat) (a : Table) (b : IDs) (row : Nat → Nat) :=
  let us := ids a ++ b
  let mul := precision us i / gridBefore i a b
  storeRow us fun x =>
    let w := readings k us row x + 1
    if x ∈ ids a then min w (lookup x a * mul) else w

def previous (xs : List IDs) (obs : Answers) (i : Nat) :=
  storeRow (xs.take i).flatten (Dyadic.clip xs obs (i-1))

variable {xs : List IDs} {obs : Answers} {i x : Nat} {k : Option LSM.Schema}

theorem row_ids (us : IDs) (f : Nat → Nat) : ids (storeRow us f) = us := by
  simp [ids,storeRow,List.map_map,Function.comp_def]

theorem row_value (us : IDs) (f : Nat → Nat) :
    lookup x (storeRow us f)=if x ∈ us then f x else 1 := by
  induction us with
  | nil => simp [storeRow,lookup]
  | cons y ys ih =>
    change lookup x ((y,f y)::storeRow ys f) = _
    rw [lookup,ih]
    by_cases hit : x=y <;> simp [hit]

theorem read_value (xs : List IDs) (k : Option LSM.Schema) (obs : Answers) (i : Nat) :
    (fun x => lookup x (previous xs (observe k xs obs) (i+1))) =
      Dyadic.clip xs (observe k xs obs) i := by
  funext x
  rw [previous,Nat.add_sub_cancel,row_value]
  split
  · rfl
  · rename_i h
    change x ∉ arrived xs i at h
    have no : observe k xs obs i x=0 := by
      cases k <;> simp [observe,visible,masked,h]
    cases i with
    | zero => simp [Dyadic.clip,no]
    | succ i =>
      have gone : x ∉ arrived xs i := fun hx => h (LSM.grow (Nat.le_succ _) hx)
      simp [Dyadic.clip,no,gone]

theorem append_eq (hi : i<xs.length) (obs : Answers) :
    ids (previous xs obs i) ++ xs[i] = arrived xs i := by
  rw [previous,row_ids,arrived,List.take_succ_eq_append_getElem hi,List.flatten_append]
  simp

theorem before_eq (hi : i<xs.length) (obs : Answers) :
    gridBefore i (previous xs obs i) xs[i] = den xs (i-1) := by
  rw [gridBefore,append_eq hi,previous,row_ids]
  cases i with
  | zero => rfl
  | succ i => rfl

theorem refresh_eq (hi : i<xs.length) (obs : Answers) (k : Option LSM.Schema) :
    refresh k i (previous xs (observe k xs obs) i) xs[i] (obs i) =
      previous xs (observe k xs obs) (i+1) := by
  unfold refresh
  simp only [append_eq hi,before_eq hi]
  change storeRow (arrived xs i) _ = storeRow (arrived xs i) (Dyadic.clip xs (observe k xs obs) i)
  apply List.map_congr_left
  intro x hx
  have agree : readings k (arrived xs i) (obs i) x=observe k xs obs i x := by
    cases k <;> simp [observe,visible,masked,readings,hx]
  simp only [agree]
  cases i with
  | zero => simp [previous,row_ids,Dyadic.clip]
  | succ i =>
    have eq := congrFun (read_value xs k obs i) x
    rw [eq,previous,row_ids,Dyadic.clip]
    rfl

#print axioms read_value
#print axioms refresh_eq
end Ticket.Threshold.Pieces
