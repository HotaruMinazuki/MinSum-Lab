import TSStream

/-! A maximal monetary unit is never needed to store a run. A span of
    arbitrary width carries one version, descending heights and ascending
    clock positions. Expansion appears only in the specification. -/
namespace Ticket.Threshold.Runs
open Machine

structure Span where
  x : Nat
  low : Nat
  issued : Nat
  clock : Nat
  width : Nat
deriving Repr, DecidableEq

abbrev Book := List Span

def Span.raw (a : Span) := Mint a.issued a.clock (Dilate.block a.x a.low a.width)

def raw (as : Book) := as.flatMap Span.raw
def mass (as : Book) := total Span.width as

def Span.grow (k : Nat) (a : Span) : Span :=
  ⟨a.x,a.low*k,a.issued*k,a.clock*k,a.width*k⟩

def fresh (w : Nat → Nat) (t : Nat) : Nat → IDs → Book
  | _,[] => []
  | s,x::xs =>
    let later := fresh w t (s+w x) xs
    if w x=0 then later else ⟨x,0,t,s,w x⟩::later

def Span.completed (t : Nat) (a : Span) := min a.width (t-a.clock)
def Span.before (t : Nat) (a : Span) : Span :=
  ⟨a.x,a.low+(a.width-a.completed t),a.issued,a.clock,a.completed t⟩
def Span.after (t : Nat) (a : Span) : Span :=
  ⟨a.x,a.low,a.issued,a.clock+a.completed t,a.width-a.completed t⟩

def keep (x : Span) (xs : Book) := if x.width=0 then xs else x::xs
def completed (t : Nat) (xs : Book) := total (Span.completed t) xs
def remaining (t : Nat) (xs : Book) := mass xs-completed t xs

def pending (t : Nat) : Book → Book
  | [] => []
  | x::xs => keep (x.after t) (pending t xs)

def emit (t : Nat) : Nat → Book → Book
  | _,[] => []
  | s,x::xs => keep {x.before t with issued:=t,clock:=s} (emit t (s+x.completed t) xs)

def refill (t s : Nat) (xs : Book) := emit t s xs ++ pending t xs

@[simp] theorem raw_nil : raw []=[] := rfl
@[simp] theorem raw_cons (x : Span) (xs : Book) : raw (x::xs)=x.raw++raw xs := rfl
@[simp] theorem raw_append (xs ys : Book) : raw (xs++ys)=raw xs++raw ys := List.flatMap_append
@[simp] theorem span_length (x : Span) : x.raw.length=x.width := by simp [Span.raw]

@[simp] theorem raw_length (xs : Book) : (raw xs).length=mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [raw_cons,List.length_append,span_length,ih]; rfl

theorem grow_block (k x offset n : Nat) :
    Dilate.block x (offset*k) (n*k)=(Dilate.block x offset n).flatMap (Dilate.tags k) := by
  induction n with
  | zero => simp [Dilate.block]
  | succ n ih =>
    rw [Nat.succ_mul,Dilate.block_add,ih,Dilate.block,List.flatMap_cons]
    simp only [Dilate.tags,Nat.add_mul]

theorem grow_raw (k : Nat) (xs : Book) :
    raw (xs.map (Span.grow k))=Dilate.log k (raw xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,raw_cons,raw_cons,ih,Dilate.log_append]
    simp only [Span.raw,Span.grow,grow_block,Dilate.mint]

theorem fresh_raw (w : Nat → Nat) (t s : Nat) (ids : IDs) :
    raw (fresh w t s ids) = Mint t s ((scheduleMarks w t s ids).map tag) := by
  induction ids generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [fresh,scheduleMarks,List.map_append,Dilate.unit_tags,mint_add,Dilate.block_length]
    split
    · rename_i no
      rw [ih,no]
      rfl
    · rw [raw_cons,ih]
      rfl

theorem Span.raw_split (x : Span) (t : Nat) :
    x.raw=(x.before t).raw++(x.after t).raw := by
  have eq : x.width-x.completed t+x.completed t=x.width :=
    Nat.sub_add_cancel (Nat.min_le_left _ _)
  have parts := Dilate.block_add x.x x.low (x.width-x.completed t) (x.completed t)
  rw [eq] at parts
  rw [Span.raw,parts,mint_add,Dilate.block_length]
  rfl

theorem Span.first (x : Span) (t : Nat) :
    done t x.raw=(x.before t).raw ∧ left t x.raw=(x.after t).raw := by
  have before : ∀ a ∈ (x.before t).raw, a.tick<t := by
    intro a ha
    have high := (mint_mem ha).2.2.2.2
    simp only [Span.before,Dilate.block_length] at high
    have low := (mint_mem ha).2.2.2.1
    simp only [Span.before] at low
    have bound : x.completed t≤t-x.clock := Nat.min_le_right _ _
    omega
  have after : ∀ a ∈ (x.after t).raw, t≤a.tick := by
    intro a ha
    have low := (mint_mem ha).2.2.2.1
    have high := (mint_mem ha).2.2.2.2
    simp only [Span.after,Dilate.block_length] at low high
    have lt : x.completed t<x.width := by omega
    have eq : x.completed t=t-x.clock := Nat.min_eq_right (by
      apply Nat.le_of_not_gt
      intro other
      have same : x.completed t=x.width := Nat.min_eq_left (by omega)
      omega)
    omega
  have db : done t (x.before t).raw=(x.before t).raw :=
    List.filter_eq_self.mpr (fun a ha => decide_eq_true (before a ha))
  have da : done t (x.after t).raw=[] :=
    List.filter_eq_nil_iff.mpr (fun a ha eq =>
      Nat.not_lt_of_le (after a ha) (of_decide_eq_true eq))
  have lb : left t (x.before t).raw=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [expired,before a ha]
  have la : left t (x.after t).raw=(x.after t).raw := by
    apply List.filter_eq_self.mpr
    intro a ha
    simp [expired,after a ha]
  rw [x.raw_split t,done_add,left_add,db,da,lb,la]
  simp

theorem raw_keep (x : Span) (xs : Book) :
    raw (keep x xs)=x.raw++raw xs := by
  unfold keep
  split
  · rename_i no
    have emp := List.eq_nil_of_length_eq_zero ((span_length x).trans no)
    rw [emp,List.nil_append]
  · rfl

@[simp] theorem completed_eq (t : Nat) (xs : Book) :
    (done t (raw xs)).length=completed t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [raw_cons,done_add,List.length_append,(x.first t).1,span_length,ih]
    rfl

@[simp] theorem remaining_eq (t : Nat) (xs : Book) :
    (left t (raw xs)).length=remaining t xs := by
  have all := volume t (raw xs)
  rw [completed_eq,raw_length] at all
  unfold remaining
  omega

@[simp] theorem pending_eq (t : Nat) (xs : Book) :
    raw (pending t xs)=left t (raw xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [pending,raw_keep,ih,raw_cons,left_add,(x.first t).2]

@[simp] theorem emit_eq (t s : Nat) (xs : Book) :
    raw (emit t s xs)=issue t s (raw xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [emit,raw_keep,ih,raw_cons,issue_add,(x.first t).1,span_length]
    simp only [issue,(x.first t).1]
    simp only [Span.raw,mint_tags,Span.before]

@[simp] theorem refill_eq (t s : Nat) (xs : Book) :
    raw (refill t s xs)=renew t s (raw xs) := by
  rw [refill,raw_append,emit_eq,pending_eq,renew]

#print axioms grow_raw
#print axioms fresh_raw
#print axioms refill_eq
end Ticket.Threshold.Runs
