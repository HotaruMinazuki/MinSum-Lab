import TSCFiles

namespace Ticket.Threshold.Runs
open Machine

structure Queue where
  base : File
  locked : List File
  todo : List File
  outer : List Bucket

def Queue.unpack (a : Queue) : Site :=
  ⟨a.base.unpack,a.locked.map File.unpack,a.todo.map File.unpack,a.outer.map Bucket.unpack⟩

def Queue.fuel (a : Queue) := a.todo.length+(all a.outer).length
def Queue.gap (a : Queue) (t : Nat) := a.base.due-balance t a.locked
def Queue.issued (a : Queue) (t : Nat) := emit t a.base.due (schedule a.locked)
def Queue.made (a : Queue) (t : Nat) : File :=
  let book := schedule a.locked
  ⟨keys a.locked,refill t a.base.due book,a.base.due+completed t book⟩
def Queue.certain (a : Queue) (t : Nat) :=
  let book := schedule a.locked
  balance t a.locked + completed t book - remaining t book

def collect (t : Nat) (base : File) (locked xs : List File) (ps : List Bucket) : Queue :=
  let e := base.due+completed t (schedule locked)
  ⟨base,locked,xs++all (included e ps),outside e ps⟩

inductive Move where
  | stop
  | take (x : File) (tail : List File)
  | park (p : Bucket) (other : List Bucket)

def Move.unpack : Move → Decision
  | .stop => .stop
  | .take x xs => .take x.unpack (xs.map File.unpack)
  | .park p ps => .park p.unpack (ps.map Bucket.unpack)

def select (d : Nat) (xs : List File) (ps : List Bucket) : Move :=
  match rankFiles xs, rankBuckets ps with
  | [],[] => .stop
  | [],p::tail => if p.wake<d then .park p tail else .stop
  | x::xs,[] => if x.due≤d then .take x xs else .stop
  | x::xs,p::tail =>
    if x.due≤d ∧ x.due≤p.wake then .take x xs
    else if p.wake<d then .park p tail else .stop

def Queue.finish (a : Queue) (t wake : Nat) : Answer :=
  if a.locked=[] then
    ⟨⟨a.base,[],a.base.due,0⟩ :: a.outer,[]⟩
  else
    ⟨⟨a.made t,a.base::a.todo,wake,a.certain t⟩ :: a.outer,a.issued t⟩

def Queue.attach (a : Queue) (t : Nat) (p : Bucket) (ps : List Bucket) : Answer :=
  let extra := if a.locked=[] then [] else [a.made t]
  let r := {p with rest := p.rest ++ (a.base :: (extra ++ a.todo))}
  ⟨r::ps,a.issued t⟩

def Queue.take (a : Queue) (t : Nat) (x : File) (xs : List File) :=
  collect t a.base (a.locked++[x]) xs a.outer

def scan (t : Nat) (a : Queue) : Nat → Answer
  | 0 => a.finish t (a.gap t)
  | n+1 =>
    match select (a.gap t) a.todo a.outer with
    | .stop => a.finish t (a.gap t)
    | .park p rest => a.attach t p rest
    | .take x tail =>
      let b := a.take t x tail
      if a.base.due ≤ x.due+balance t b.locked then b.finish t x.due
      else scan t b n

def arrange (t : Nat) (b : File) (xs : List File) (ps : List Bucket) :=
  let a := collect t b [] xs ps
  scan t a (a.fuel+1)

@[simp] theorem fuel_map (a : Queue) : a.unpack.fuel=a.fuel := by
  simp [Site.fuel,Queue.unpack,Queue.fuel]

@[simp] theorem gap_map (a : Queue) (t : Nat) : a.unpack.gap t=a.gap t := by
  simp [Site.gap,Queue.unpack,Queue.gap]

@[simp] theorem issued_map (a : Queue) (t : Nat) :
    a.unpack.issued t=raw (a.issued t) := by
  simp [Site.issued,Queue.unpack,Queue.issued]

@[simp] theorem made_map (a : Queue) (t : Nat) :
    a.unpack.made t=(a.made t).unpack := by
  simp [Site.made,Queue.unpack,Queue.made,File.unpack,Site.E]

@[simp] theorem certain_map (a : Queue) (t : Nat) :
    a.unpack.certain t=a.certain t := by
  simp [Site.certain,Queue.unpack,Queue.certain]

@[simp] theorem collect_map (t : Nat) (b : File) (q xs : List File) (ps : List Bucket) :
    site t b.unpack (q.map File.unpack) (xs.map File.unpack) (ps.map Bucket.unpack)=
      (collect t b q xs ps).unpack := by
  simp [site,collect,Queue.unpack]

@[simp] theorem select_map (d : Nat) (xs : List File) (ps : List Bucket) :
    pick d (xs.map File.unpack) (ps.map Bucket.unpack)=(select d xs ps).unpack := by
  simp only [pick,select,rank_map,order_map]
  cases rankFiles xs <;> cases rankBuckets ps <;>
    simp only [List.map_nil,List.map_cons,stamp,clock] <;> repeat' first | rfl | split

@[simp] theorem finish_map (a : Queue) (t f : Nat) :
    a.unpack.finish t f=(a.finish t f).unpack := by
  have empty : a.unpack.locked=[] ↔ a.locked=[] := List.map_eq_nil_iff
  simp only [Site.finish,Queue.finish,empty,made_map,certain_map,issued_map]
  split <;> rfl

@[simp] theorem attach_map (a : Queue) (t : Nat) (p : Bucket) (ps : List Bucket) :
    a.unpack.attach t p.unpack (ps.map Bucket.unpack)=(a.attach t p ps).unpack := by
  have empty : a.unpack.locked=[] ↔ a.locked=[] := List.map_eq_nil_iff
  simp only [Site.attach,Queue.attach,empty,made_map,issued_map]
  split <;> simp [Queue.unpack,Answer.unpack,Bucket.unpack]

@[simp] theorem take_map (a : Queue) (t : Nat) (x : File) (xs : List File) :
    a.unpack.grow t x.unpack (xs.map File.unpack)=(a.take t x xs).unpack := by
  rw [Site.grow,Queue.take,← collect_map,List.map_append,List.map_singleton]
  rfl

theorem scan_map (t : Nat) (a : Queue) (n : Nat) : plan t a.unpack n=(scan t a n).unpack := by
  induction n generalizing a with
  | zero => rw [plan,scan,gap_map,finish_map]
  | succ n ih =>
    rw [plan,scan,gap_map]
    have selectEq : pick (a.gap t) a.unpack.todo a.unpack.outer=
        (select (a.gap t) a.todo a.outer).unpack := select_map _ _ _
    rw [selectEq]
    cases select (a.gap t) a.todo a.outer with
    | stop => exact finish_map _ _ _
    | park p ps => exact attach_map _ _ _ _
    | take x tail =>
      have head : a.unpack.base.due=a.base.due := rfl
      have fee : rent t (a.take t x tail).unpack.locked=balance t (a.take t x tail).locked :=
        balance_map _ _
      simp only [Move.unpack,take_map,head,stamp,fee,finish_map,ih]
      split <;> rfl

theorem arrange_map (t : Nat) (b : File) (xs : List File) (ps : List Bucket) :
    replan t b.unpack (xs.map File.unpack) (ps.map Bucket.unpack)=(arrange t b xs ps).unpack := by
  have eq : site t b.unpack [] (xs.map File.unpack) (ps.map Bucket.unpack)=
      (collect t b [] xs ps).unpack := collect_map _ _ [] _ _
  simp only [replan,arrange,eq,fuel_map,scan_map]

#print axioms select_map
#print axioms scan_map
#print axioms arrange_map
end Ticket.Threshold.Runs
