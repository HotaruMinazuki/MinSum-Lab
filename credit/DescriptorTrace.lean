import DescriptorAction

/-! Compile a whole-file coarsening path to an exact stream of
commands, using only preceding descriptors and the arrived prefix. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

def compileFrom (k : Schema) (seen : IDs) (ds : List File) :
    List IDs → List Path.Frame → List Action
  | fresh::xs,V::vs =>
    let u := seen ++ fresh
    action k u ds fresh V :: compileFrom k u (next k u ds V) xs vs
  | _,_ => []

inductive Reports (k : Schema) (xs : List IDs) : Nat → Path.Frame →
    List Path.Frame → List Action → Prop
  | nil {i : Nat} {old : Path.Frame} : Reports k xs i old [] []
  | cons {i : Nat} {old now : Path.Frame} {cs : List Path.Frame} {a : Action}
      {as : List Action} :
      Correct k (arrived xs i) old (get xs i) now a →
      Reports k xs (i+1) now cs as →
      Reports k xs i old (now::cs) (a::as)

theorem Reports.length {k : Schema} {xs : List IDs} {i : Nat} {old : Path.Frame}
    {cs : List Path.Frame} {as : List Action} (run : Reports k xs i old cs as) :
    as.length = cs.length := by
  induction run with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Reports.frame {k : Schema} {xs : List IDs} {i : Nat} {old : Path.Frame}
    {cs : List Path.Frame} {as : List Action} (run : Reports k xs i old cs as)
    {j : Nat} (inside : j < cs.length) :
    ∃ a, as[j]? = some a ∧
      Correct k (arrived xs (i+j)) (Path.view (old::cs) j) (get xs (i+j)) (Path.view cs j) a := by
  induction run generalizing j with
  | nil => contradiction
  | @cons i old now cs a as head _ ih =>
    cases j with
    | zero => exact ⟨a,rfl,head⟩
    | succ j =>
      rw [List.getElem?_cons_succ,Path.view_succ,Path.view_succ,show i+(j+1) = i+1+j by omega]
      exact ih (Nat.lt_of_succ_lt_succ inside)

theorem reports_from {k : Schema} {xs rem : List IDs} {vs : List Path.Frame}
    {prev : Path.Frame} {i : Nat} {r : List Slot} (ord : Ordered k xs)
    (u : Raw.valid xs) (run : Runs prev rem vs) (rest : xs.drop i = rem)
    (stored : Stored k xs i r) (before : virtual r = prev)
    (labels : prev.flatten.Perm (xs.take i).flatten) :
    Reports k xs i (Discard.prune k (xs.take i).flatten (display r))
      (Discard.scan k xs i (projectFrom k xs i r vs))
      (compileFrom k (xs.take i).flatten (table k r) rem vs) := by
  induction run generalizing i r with
  | nil => exact .nil
  | @cons prev V fresh rem vs merge _ ih =>
    have len := congrArg List.length rest
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at rest
    obtain ⟨head,tail⟩ := List.cons.inj rest
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    rw [row] at merge ⊢
    have current : V.flatten.Perm (arrived xs i) := by
      rw [← Fractional.arrived_step inside]
      exact merge.records.trans ((labels.append_left _).trans List.perm_append_comm)
    have nd := current.nodup_iff.mpr (arrived_nd u i)
    have sub : ∀ H ∈ V, H ⊆ arrived xs i := by
      intro H hH x hx
      exact current.mem_iff.mp (List.mem_flatten.mpr ⟨H,hH,hx⟩)
    have priorND : (virtual r).flatten.Nodup := by
      rw [before]
      apply labels.nodup_iff.mpr
      have present := arrived_nd u i
      rw [← Fractional.arrived_step inside] at present
      exact (List.pairwise_append.mp present).1
    have ready : Ready k xs i r V := by
      refine ⟨ord,u,inside,stored,priorND,?_,nd,merge.files,sub⟩
      intro a ha
      apply merge.old
      rw [← before]
      exact List.mem_map_of_mem ha
    rw [compileFrom,Fractional.arrived_step inside,projectFrom,Discard.scan]
    refine .cons (ready.correct merge.batch) ?_
    rw [ready.next_table]
    exact ih tail (store stored sub) (shadow_eq _ _ _ _) current

theorem reports {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (u : Raw.valid xs) (cert : Certified xs vs) :
    Reports k xs 0 [] (Discard.collect k xs (project k xs vs)) (compileFrom k [] [] xs vs) :=
  reports_from (i:=0) (r:=[]) ord u cert.steps List.drop_zero (by intro a h; contradiction)
    rfl (List.Perm.refl [])

#print axioms Reports.frame
#print axioms reports_from
#print axioms reports
end Ticket.LSM.Descriptor
