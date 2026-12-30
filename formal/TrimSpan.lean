import TrimQuote
import TSCDriver

/-! Delete all heights at or above the new ceiling by shortening each
descending span from the front. A span that vanishes need not be kept. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Runs

def tail (w : Nat → Nat) (s : Span) :=
  s.after (s.clock + (s.low+s.width - w s.x))

def shrink (w : Nat → Nat) : Book → Book
  | [] => []
  | s::ss => Runs.keep (tail w s) (shrink w ss)

def reduce (w : Nat → Nat) (f : Runs.File) :=
  {f with jobs := shrink w f.jobs}

def update (w : Nat → Nat) (p : Bucket) : Bucket :=
  let f := reduce w p.root
  ⟨f,p.rest.map (reduce w),p.wake,
   p.bonus + (completed p.wake p.root.jobs - completed p.wake f.jobs)⟩

def compact (w : Nat → Nat) (ps : List Bucket) := ps.map (update w)

theorem span_mem {s : Span} {a : Mark} (ha : a ∈ s.raw) :
    a.x=s.x ∧ s.low ≤ a.height ∧ a.height < s.low+s.width :=
  Changing.block_mem (mint_mem ha).1

theorem raw_tail (w : Nat → Nat) (s : Span) :
    (tail w s).raw=Changing.thin w s.raw := by
  let u := s.clock + (s.low+s.width-w s.x)
  have done : s.completed u = min s.width (s.low+s.width-w s.x) := by
    rw [Span.completed,show u-s.clock = s.low+s.width-w s.x by unfold u; omega]
  have yes : (s.after u).raw.filter (Changing.keep w) = (s.after u).raw := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨key,low,hi⟩ := span_mem ha
    apply decide_eq_true
    simp only [Span.after,key] at *
    omega
  have no : (s.before u).raw.filter (Changing.keep w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha keep
    obtain ⟨key,low,hi⟩ := span_mem ha
    have less : a.height < w a.x := of_decide_eq_true keep
    simp only [Span.before,key] at *
    omega
  rw [Changing.thin,s.raw_split u,List.filter_append,no,yes,List.nil_append]
  rfl

theorem raw_shrink (w : Nat → Nat) (js : Book) :
    raw (shrink w js)=Changing.thin w (raw js) := by
  induction js with
  | nil => rfl
  | cons s ss ih =>
    rw [shrink,raw_keep,raw_tail,ih,raw_cons]
    exact (List.filter_append (p:=Changing.keep w) (l₁:=s.raw) (l₂:=raw ss)).symm

theorem reduce_eq (w : Nat → Nat) (f : Runs.File) :
    (reduce w f).unpack=Changing.trim w f.unpack := by
  simp [reduce,Runs.File.unpack,raw_shrink,Changing.trim]

theorem update_eq (w : Nat → Nat) (p : Bucket) :
    (update w p).unpack=Changing.revise w p.unpack := by
  simp only [update,Changing.revise,← reduce_eq,root,rest,clock,Bucket.unpack,
    List.map_map,Function.comp_def]
  simp [reduce,Changing.trim,Runs.File.unpack,raw_shrink,← completed_eq]

theorem compact_eq (w : Nat → Nat) (ps : List Bucket) :
    (compact w ps).map Bucket.unpack=Changing.cut w (ps.map Bucket.unpack) := by
  simp only [compact,Changing.cut,List.map_map,Function.comp_def,update_eq]

#print axioms raw_tail
#print axioms compact_eq
end Ticket.Threshold.Pieces
