import Five

/-!
An executable tick of the whole-file algorithm. All identifiers in a list
are version numbers. A chunk carries a nominal value and a deadline.
The prefix is *accounting*, not a separate physical file.
The model, horizon, proof clocks and competitor do not occur in execute.
-/
namespace Ticket.Machine

abbrev IDs := List Nat

structure Chunk where
  xs : IDs
  mass : Nat
  due : Nat
deriving Repr, DecidableEq

structure Bank where
  root : Chunk
  pre : Chunk
  rest : List Chunk
deriving Repr, DecidableEq

def Bank.main (b : Bank) : Chunk :=
  ⟨b.root.xs ++ b.pre.xs, b.root.mass + b.pre.mass, b.root.due⟩

def Bank.files (b : Bank) := b.main :: b.rest
def files (bs : List Bank) := bs.flatMap Bank.files
def contents (fs : List Chunk) := fs.flatMap Chunk.xs
def cover (bs : List Bank) := (files bs).map Chunk.xs
def total {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum
def mass := total Chunk.mass
def gap (t : Nat) (f : Chunk) := f.due - t
def debt (t : Nat) := total (gap t)

@[simp] theorem sum_join (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a <;> simp [*, Nat.add_assoc]

@[simp] theorem total_nil {α : Type} (f : α → Nat) : total f [] = 0 := rfl

@[simp] theorem total_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    total f (x::xs) = f x + total f xs := rfl

@[simp] theorem total_join {α : Type} (f : α → Nat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by simp [total]

theorem total_perm {α : Type} (f : α → Nat) {xs ys : List α} (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [total_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem total_mono {α : Type} {f g : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add hx (ih hs)

theorem total_mem {α : Type} (f : α → Nat) {xs : List α} {x : α} (h : x ∈ xs) :
    f x ≤ total f xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl|later
    · omega
    · have bound := ih later
      omega

@[simp] theorem files_nil : files [] = [] := rfl
@[simp] theorem files_cons (b : Bank) (bs : List Bank) :
    files (b::bs) = b.main :: (b.rest ++ files bs) := rfl
@[simp] theorem files_add (bs cs : List Bank) :
    files (bs++cs) = files bs ++ files cs := by simp [files]
@[simp] theorem contents_nil : contents [] = [] := rfl
@[simp] theorem contents_cons (f : Chunk) (fs : List Chunk) :
    contents (f::fs) = f.xs ++ contents fs := rfl
@[simp] theorem contents_add (fs gs : List Chunk) :
    contents (fs++gs) = contents fs ++ contents gs := by simp [contents]

theorem contents_mem {f : Chunk} {fs : List Chunk} {x : Nat}
    (hf : f ∈ fs) (hx : x ∈ f.xs) : x ∈ contents fs :=
  List.mem_flatMap.mpr ⟨f,hf,hx⟩

theorem contents_unique {xs : IDs} (h : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    constructor
    · have here := h x
      simp at here
      exact List.count_eq_zero.mp here
    · apply ih
      intro y
      have here := h y
      simp only [List.count_cons] at here
      omega

theorem tagged {xs : IDs} {x : Nat} (h : x ∈ xs) : 0 < xs.count x :=
  List.count_pos_iff.mpr h

def ripe (t : Nat) (f : Chunk) := decide (f.due ≤ t)
def early (t : Nat) (b : Bank) := decide (b.root.due ≤ t)

def mature (t : Nat) (fs : List Chunk) := fs.filter (ripe t)
def later (t : Nat) (fs : List Chunk) := fs.filter (fun f => !ripe t f)

/-- A harvest stores released IDs and their old credit separately.
The start time is the latest deadline among sources, or now. -/
structure Harvest where
  out : IDs
  old : Nat
  held : IDs
  carry : Nat
  start : Nat
  pool : List Chunk
  idle : List Bank
deriving Repr

def Harvest.plus (a b : Harvest) : Harvest :=
  ⟨a.out ++ b.out, a.old+b.old, a.held ++ b.held, a.carry+b.carry,
    max a.start b.start, a.pool ++ b.pool, a.idle ++ b.idle⟩

def Harvest.wake (t : Nat) (b : Bank) : Harvest :=
  if b.root.due ≤ t then
    ⟨contents b.files, mass b.files, [], 0, t, [], []⟩
  else if mature t b.rest = [] then
    ⟨[],0,[],0,t,[],[b]⟩
  else
    ⟨b.pre.xs ++ contents (mature t b.rest),
      b.pre.mass + mass (mature t b.rest),
      b.root.xs,b.root.mass,b.root.due,later t b.rest,[]⟩

def takeAll (t : Nat) (fresh : IDs) : List Bank → Harvest
  | [] => ⟨fresh,0,[],0,t,[],[]⟩
  | b::bs => (Harvest.wake t b).plus (takeAll t fresh bs)

def lowID (f : Chunk) := f.xs.foldl min (f.xs.headD 0)
def key (f g : Chunk) :=
  decide (f.due < g.due ∨ (f.due = g.due ∧ lowID f ≤ lowID g))
def ranked (fs : List Chunk) := fs.mergeSort key

/-- Stop at the first file that would reach or exceed the threshold. -/
def pack : List Chunk → Nat → List Chunk × List Chunk
  | [], _ => ([],[])
  | f::fs, budget =>
    if f.mass < budget then
      let rest := pack fs (budget-f.mass)
      (f::rest.1,rest.2)
    else ([], f::fs)

def latest : List Chunk → Nat
  | [] => 0
  | f::fs => max f.due (latest fs)

def collect (fs : List Chunk) : Chunk := ⟨contents fs, mass fs, latest fs⟩

def takeIn (endTime : Nat) (bs : List Bank) := bs.filter (early endTime)
def leave (endTime : Nat) (bs : List Bank) := bs.filter (fun b => !early endTime b)

def Harvest.weight (a : Harvest) (price : Nat → Nat) := total price a.out
def Harvest.limit (a : Harvest) (price : Nat → Nat) := a.weight price + a.carry
def Harvest.finish (a : Harvest) (price : Nat → Nat) (t : Nat) :=
  if a.limit price = 0 then t+1 else a.start + a.weight price
def Harvest.root (a : Harvest) (price : Nat → Nat) (t : Nat) : Chunk :=
  ⟨a.out ++ a.held, a.limit price, a.finish price t⟩

/-- For a zero-mass event make one zero file with a one-tick lease.
No sleeping files are adopted in this branch. At the next tick this
file always matures and can be folded into a new positive main. -/
def assemble (root : Chunk) (fs : List Chunk) (bs : List Bank) : List Bank :=
  if root.mass = 0 then
    if root.xs = [] then bs
    else ⟨root,collect [],[]⟩::bs
  else
    let queue := ranked (fs ++ files (takeIn root.due bs))
    let p := pack queue root.mass
    ⟨root,collect p.1,p.2⟩ :: leave root.due bs

def Harvest.output (a : Harvest) (price : Nat → Nat) (t : Nat) :=
  assemble (a.root price t) a.pool a.idle

def execute (t : Nat) (price : Nat → Nat) (fresh : IDs) (bs : List Bank) : List Bank :=
  (takeAll t fresh bs).output price t

end Ticket.Machine
