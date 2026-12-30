import DescriptorTrace

/-! A slot-free heap-and-descriptor controller for LSM files. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Leftist.View Dyadic Surface

structure Cursor where
  heap : Shadow.Cursor
  files : List File
deriving Repr

def begin : Cursor := ⟨Shadow.begin,[]⟩

def step (k : Schema) (c : Cursor) (i : Nat) (fresh : IDs)
    (row : Nat → Nat) : Cursor × Action :=
  let heap := Shadow.step k c.heap i fresh row
  let u := heap.live.seen
  let V := expose heap.live.stack
  (⟨heap,next k u c.files V⟩,action k u c.files fresh V)

def scan (k : Schema) (obs : Answers) (c : Cursor) (i : Nat) : List IDs → List Action
  | [] => []
  | fresh::xs =>
    let moved := step k c i fresh (obs i)
    moved.2 :: scan k obs moved.1 (i+1) xs

def run (k : Schema) (xs : List IDs) (obs : Answers) := scan k obs begin 0 xs

theorem scan_eq (k : Schema) (obs : Answers) (c : Cursor) (i : Nat) (xs : List IDs) :
    scan k obs c i xs =
      compileFrom k c.heap.live.seen c.files xs (Shadow.scan k obs c.heap i xs) := by
  induction xs generalizing i c with
  | nil => rfl
  | cons fresh xs ih =>
    rw [scan,ih,Shadow.scan,compileFrom]
    rfl

theorem run_eq (k : Schema) (xs : List IDs) (obs : Answers) :
    run k xs obs = compileFrom k [] [] xs (Shadow.plan k xs obs) :=
  scan_eq k obs begin 0 xs

theorem verified {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) :
    Reports k xs 0 [] (Latest.output k xs obs) (run k xs obs) := by
  obtain ⟨cert,eq⟩ := Shadow.certified u k obs
  rw [run_eq,Latest.output,eq]
  exact reports ord u cert

theorem length {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) :
    (run k xs obs).length = xs.length :=
  (verified ord u obs).length.trans (Surface.latest ord u obs).legal.1.symm

theorem frame {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) {i : Nat} (inside : i < xs.length) :
    let cs := Latest.output k xs obs
    ∃ a, (run k xs obs)[i]? = some a ∧
      Correct k (arrived xs i) (Path.state cs i) (get xs i) (Path.view cs i) a := by
  have hi : i < (Latest.output k xs obs).length := by
    rw [← (Surface.latest ord u obs).legal.1]; exact inside
  have step := (verified ord u obs).frame hi
  rw [Nat.zero_add,state_view] at step
  exact step

theorem jobs {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) {i : Nat} (inside : i < xs.length)
    {a : Action} (out : (run k xs obs)[i]? = some a)
    {j : Job} (job : j ∈ a.tasks) :
    ∃ r, j.read = table k r ∧ (∀ a ∈ r, payload k a.surface ⊆ a.shadow) ∧
      ∀ x, x ∈ payload k (frozen k (arrived xs i) j.target) ↔
      ((j.batch = true ∧ x ∈ get xs i) ∨ x ∈ (r.map Slot.surface).flatMap (payload k)) ∧
      Fresh k (arrived xs i) x := by
  obtain ⟨b,eq,ok⟩ := frame ord u obs inside
  have same := Option.some.inj (out.symm.trans eq)
  subst b
  rw [← Fractional.arrived_step inside] at ok ⊢
  exact ok.realize ((Surface.latest ord u obs).step i inside) job

#print axioms scan_eq
#print axioms verified
#print axioms length
#print axioms frame
#print axioms jobs
end Ticket.LSM.Descriptor
