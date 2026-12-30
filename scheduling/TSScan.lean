import TSBox

/-! The executable planning scan. We admit one file at a time and
    immediately take in the pools reached by its newly scheduled tail. -/
namespace Ticket.Threshold
open Machine

def boxLE (x y : Box) := decide (x.due ≤ y.due)
def poolLE (x y : Pool) :=
  decide (x.wake < y.wake ∨ (x.wake=y.wake ∧ y.cap ≤ x.cap))

def rank (xs : List Box) := xs.mergeSort boxLE
def order (ps : List Pool) := ps.mergeSort poolLE

theorem rank_cons {x : Box} {xs ys : List Box} (eq : rank xs = x::ys) :
    xs.Perm (x::ys) ∧ ∀ y ∈ ys, x.due ≤ y.due := by
  have perm := List.mergeSort_perm xs boxLE
  have sorted : (rank xs).Pairwise (fun a b => boxLE a b=true) :=
    List.sorted_mergeSort (by simp [boxLE]; intros; omega)
      (by simp [boxLE]; intros; omega) _
  change (rank xs).Perm xs at perm
  rw [eq] at perm sorted
  exact ⟨perm.symm,fun y hy => of_decide_eq_true ((List.pairwise_cons.mp sorted).1 y hy)⟩

theorem rank_nil {xs : List Box} (eq : rank xs = []) : xs=[] := by
  have h := (List.mergeSort_perm xs boxLE).length_eq
  change (rank xs).length=xs.length at h
  rw [eq] at h
  exact List.eq_nil_of_length_eq_zero h.symm

theorem order_cons {x : Pool} {xs ys : List Pool} (eq : order xs = x::ys) :
    xs.Perm (x::ys) ∧
      ∀ y ∈ ys, x.wake ≤ y.wake ∧ (x.wake=y.wake → y.cap ≤ x.cap) := by
  have perm := List.mergeSort_perm xs poolLE
  have sorted : (order xs).Pairwise (fun a b => poolLE a b=true) :=
    List.sorted_mergeSort (by simp [poolLE]; intros; omega)
      (by simp [poolLE]; intros; omega) _
  change (order xs).Perm xs at perm
  rw [eq] at perm sorted
  refine ⟨perm.symm,?_⟩
  intro y hy
  have enough := (List.pairwise_cons.mp sorted).1 y hy
  simp only [poolLE,decide_eq_true_eq] at enough
  omega

theorem order_nil {ps : List Pool} (eq : order ps = []) : ps=[] := by
  have h := (List.mergeSort_perm ps poolLE).length_eq
  change (order ps).length=ps.length at h
  rw [eq] at h
  exact List.eq_nil_of_length_eq_zero h.symm

def captured (cap : Nat) (ps : List Pool) := ps.filter fun b => decide (b.cap ≤ cap)
def free (cap : Nat) (ps : List Pool) := ps.filter fun b => !decide (b.cap ≤ cap)

@[simp] theorem captured_mem {p : Pool} {e : Nat} {ps : List Pool} :
    p ∈ captured e ps ↔ p ∈ ps ∧ p.cap ≤ e := by simp [captured]

@[simp] theorem free_mem {p : Pool} {e : Nat} {ps : List Pool} :
    p ∈ free e ps ↔ p ∈ ps ∧ e < p.cap := by simp [free]

theorem split_perm (e : Nat) (ps : List Pool) :
    (captured e ps ++ free e ps).Perm ps := List.filter_append_perm _ _

structure Site where
  base : Box
  locked : List Box
  todo : List Box
  outer : List Pool

def Site.stock (a : Site) := a.base :: (a.locked ++ a.todo ++ fs a.outer)
def Site.fuel (a : Site) := a.todo.length+(fs a.outer).length
def Site.E (a : Site) (t : Nat) := a.base.due + (done t (jobs a.locked)).length
def Site.gap (a : Site) (t : Nat) := a.base.due-rent t a.locked
def Site.issued (a : Site) (t : Nat) := issue t a.base.due (jobs a.locked)
def Site.made (a : Site) (t : Nat) : Box :=
  ⟨ids a.locked,renew t a.base.due (jobs a.locked),a.E t⟩
def Site.certain (a : Site) (t : Nat) :=
  rent t a.locked + (done t (jobs a.locked)).length - (left t (jobs a.locked)).length

def site (t : Nat) (root : Box) (q xs : List Box) (ps : List Pool) : Site :=
  let e := root.due+(done t (jobs q)).length
  ⟨root,q,xs++fs (captured e ps),free e ps⟩

inductive Decision where
  | stop
  | take (x : Box) (tail : List Box)
  | park (p : Pool) (other : List Pool)

def pick (d : Nat) (xs : List Box) (ps : List Pool) : Decision :=
  match rank xs, order ps with
  | [],[] => .stop
  | [],h::ts => if h.wake<d then .park h ts else .stop
  | x::xs,[] => if x.due≤d then .take x xs else .stop
  | x::xs,h::ts =>
    if x.due≤d ∧ x.due≤h.wake then .take x xs
    else if h.wake<d then .park h ts else .stop

def Choice (d : Nat) (xs : List Box) (ps : List Pool) : Decision → Prop
  | .stop => (∀ x ∈ xs, d < x.due) ∧ (∀ p ∈ ps, d ≤ p.wake)
  | .take x tail => xs.Perm (x::tail) ∧ x.due ≤ d ∧
       (∀ y ∈ tail, x.due ≤ y.due) ∧ (∀ p ∈ ps, x.due ≤ p.wake)
  | .park p rest => ps.Perm (p::rest) ∧ p.wake < d ∧
       (∀ x ∈ xs, p.wake ≤ x.due) ∧ (∀ r ∈ rest, p.wake ≤ r.wake)

theorem pick_ok (d : Nat) (xs : List Box) (ps : List Pool) :
    Choice d xs ps (pick d xs ps) := by
  unfold pick
  cases hr : rank xs with
  | nil =>
    have hx := rank_nil hr
    cases ho : order ps with
    | nil => simp [Choice,hx,order_nil ho]
    | cons p rest =>
      obtain ⟨perm,best⟩ := order_cons ho
      simp only
      split
      · exact ⟨perm,by assumption,by simp [hx],fun a ha => (best a ha).1⟩
      · refine ⟨by simp [hx],?_⟩
        intro a ha
        rcases List.mem_cons.mp (perm.mem_iff.mp ha) with eq|mem
        · subst a; omega
        · have low := (best a mem).1
          omega
  | cons x tail =>
    obtain ⟨xp,xm⟩ := rank_cons hr
    have high : ∀ y ∈ xs, x.due ≤ y.due := by
      intro y hy
      rcases List.mem_cons.mp (xp.mem_iff.mp hy) with rfl|mem
      · omega
      · exact xm y mem
    cases ho : order ps with
    | nil =>
      have pn := order_nil ho
      simp only
      split
      · exact ⟨xp,by assumption,xm,by simp [pn]⟩
      · exact ⟨fun y hy => by have := high y hy; omega,by simp [pn]⟩
    | cons p rest =>
      obtain ⟨pp,pm⟩ := order_cons ho
      have late : ∀ r ∈ ps, p.wake ≤ r.wake := by
        intro r hr
        rcases List.mem_cons.mp (pp.mem_iff.mp hr) with rfl|mem
        · omega
        · exact (pm r mem).1
      simp only
      split
      · rename_i h
        exact ⟨xp,h.1,xm,fun r hr => Nat.le_trans h.2 (late r hr)⟩
      · split
        · exact ⟨pp,by assumption,fun y hy => by have := high y hy; omega,
                 fun r hr => (pm _ hr).1⟩
        · exact ⟨fun y hy => by have := high y hy; omega,
                 fun r hr => by have := late r hr; omega⟩

structure Out where
  pools : List Pool
  marks : Log

def Site.finish (a : Site) (t wake : Nat) : Out :=
  if a.locked=[] then
    ⟨⟨a.base,[],a.base.due,0⟩ :: a.outer,[]⟩
  else
    ⟨⟨a.made t,a.base::a.todo,wake,a.certain t⟩ :: a.outer,a.issued t⟩

def Site.attach (a : Site) (t : Nat) (p : Pool) (rest : List Pool) : Out :=
  let extra := if a.locked=[] then [] else [a.made t]
  let p' := {p with rest := p.rest ++ (a.base :: (extra ++ a.todo))}
  ⟨p'::rest,a.issued t⟩

def Site.grow (a : Site) (t : Nat) (x : Box) (tail : List Box) :=
  site t a.base (a.locked++[x]) tail a.outer

def plan (t : Nat) (a : Site) : Nat → Out
  | 0 => a.finish t (a.gap t)
  | n+1 =>
    match pick (a.gap t) a.todo a.outer with
    | .stop => a.finish t (a.gap t)
    | .park p rest => a.attach t p rest
    | .take x tail =>
      let b := a.grow t x tail
      if a.base.due ≤ x.due+rent t b.locked then b.finish t x.due
      else plan t b n

def replan (t : Nat) (b : Box) (xs : List Box) (ps : List Pool) :=
  let a := site t b [] xs ps
  plan t a (a.fuel+1)

#print axioms pick_ok
end Ticket.Threshold
