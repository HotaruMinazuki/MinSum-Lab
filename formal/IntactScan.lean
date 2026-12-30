import TSAll
import WholeResult

/-!
No splitting in the threshold scan. We prove a stronger induction rule:
every predicate closed under concatenation, including the empty list,
is inherited from source files and the incoming batch.
-/
namespace Ticket.Threshold.IntactScan
open Machine

def Each (P : IDs → Prop) (xs : List Box) := ∀ b ∈ xs, P b.ids

variable {P : IDs → Prop} {xs ys : List Box} {ps : List Pool}
  {b : Box} {w : Nat → Nat} {t : Nat} {s : Store} {a : Site}

@[simp] theorem on_nil : Each P [] := by simp [Each]

@[simp] theorem on_cons : Each P (b::xs) ↔ P b.ids ∧ Each P xs :=
  List.forall_mem_cons

@[simp] theorem on_add : Each P (xs++ys) ↔ Each P xs ∧ Each P ys :=
  List.forall_mem_append

theorem Each.perm (ok : Each P xs) (p : ys.Perm xs) : Each P ys :=
  fun f h => ok f (p.subset h)

structure Closed (P : IDs → Prop) : Prop where
  nil : P []
  add : ∀ {a b}, P a → P b → P (a++b)

variable (cl : Closed P)

include cl

theorem concatenated (ok : Each P xs) : P (ids xs) := by
  induction xs with
  | nil => exact cl.nil
  | cons x xs ih => exact cl.add (on_cons.mp ok).1 (ih (on_cons.mp ok).2)

theorem finish (ok : Each P a.stock) (wake : Nat) :
    Each P (fs (a.finish t wake).pools) := by
  simp only [Site.stock,on_cons,on_add] at ok
  have made : P (a.made t).ids := concatenated cl ok.2.1.1
  rw [Site.finish]
  split
  · simpa using And.intro ok.1 ok.2.2
  · simpa [and_assoc] using And.intro made (And.intro (And.intro ok.1 ok.2.1.2) ok.2.2)

theorem attach (ok : Each P a.stock) {p : Pool} {rest : List Pool}
    (perm : a.outer.Perm (p::rest)) : Each P (fs (a.attach t p rest).pools) := by
  simp only [Site.stock,on_cons,on_add] at ok
  have ext := ok.2.2.perm (perm.symm.flatMap_right Pool.files)
  change Each P (fs (p::rest)) at ext
  simp only [fs_cons,on_cons,on_add] at ext
  have extra : Each P (if a.locked=[] then [] else [a.made t]) := by
    split
    · exact on_nil
    · exact on_cons.mpr ⟨concatenated cl ok.2.1.1,on_nil⟩
  simp only [Site.attach,fs_cons,on_cons,on_add]
  exact ⟨ext.1,⟨ext.2.1,ok.1,extra,ok.2.1.2⟩,ext.2.2⟩

theorem planned (ok : Each P a.stock) (n : Nat) : Each P (fs (plan t a n).pools) := by
  induction n generalizing a with
  | zero => exact finish cl ok _
  | succ n ih =>
    have choice := pick_ok (a.gap t) a.todo a.outer
    rw [plan]
    cases eq : pick (a.gap t) a.todo a.outer with
    | stop => exact finish cl ok _
    | park p rest =>
      rw [eq] at choice
      exact attach cl ok choice.1
    | take x tail =>
      rw [eq] at choice
      have keep : Each P (a.grow t x tail).stock :=
        (ok.perm (grow_stock (a:=a) (x:=x) (ys:=tail) choice.1)).perm
          (sweep_stock (rawGrow a x tail) t)
      dsimp only
      split
      · exact finish cl keep _
      · exact ih keep

theorem from_seed (base : P b.ids) (rest : Each P xs) (old : Each P (fs ps)) :
    Each P (fs (replan t b xs ps).pools) := by
  have good : Each P (seed b xs ps).stock := by simp [seed,Site.stock,base,rest,old]
  exact planned cl (good.perm (sweep_stock _ t)) _

theorem arrival {batch : IDs} (fresh : P batch) (ok : Each P (fs ps)) :
    Each P (fs (accept w t batch ps).pools) := by
  rw [accept]
  split
  · exact ok
  · exact from_seed cl (b:=bornBox w t batch) fresh on_nil ok

theorem raised (ok : Each P (fs ps)) : Each P (fs (wake t ps).pools) := by
  rw [wake]
  cases eq : order ps with
  | nil => exact ok
  | cons p rest =>
    have ext := ok.perm ((order_cons eq).1.symm.flatMap_right Pool.files)
    change Each P (fs (p::rest)) at ext
    simp only [fs_cons,on_cons,on_add] at ext
    dsimp only
    split
    · exact from_seed cl (b:=nextBox t p) ext.1 ext.2.1 ext.2.2
    · exact ok

theorem sealed {zs : IDs} (pending : P zs) (ok : Each P (fs ps)) (b : Box) :
    Each P (fs (sealing b zs ps)) := by
  rw [fs_sealing]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [label]
  split
  · exact cl.add pending (ok _ hx)
  · exact ok _ hx

theorem tick {batch : IDs} (fresh : P batch) (ok : Each P s.parts) :
    Each P (advance w t batch s).store.parts := by
  have old : Each P (fs s.pools) ∧ P s.pending := by
    unfold Store.parts at ok
    split at ok
    · rename_i nil
      exact ⟨ok,nil.symm ▸ cl.nil⟩
    · exact And.symm (on_cons.mp ok)
  have chosen : P (entering w batch) := by unfold entering; split <;> first | exact cl.nil | exact fresh
  have waiting : P (deferred w batch s.pending) := by
    unfold deferred
    split
    · exact cl.add fresh old.2
    · exact old.2
  have done : Each P (fs (execute w t (entering w batch) s.pools).pools) :=
    raised cl (ps:=(accept w t (entering w batch) s.pools).pools) (arrival cl chosen old.1)
  rw [advance,settle]
  split
  · rw [Store.parts]
    split
    · exact done
    · exact on_cons.mpr ⟨waiting,done⟩
  · simp only [Store.parts,if_true]
    rw [affix]
    split
    · exact done
    · split
      · exact sealed cl waiting done _
      · exact done

#print axioms planned
#print axioms tick
end Ticket.Threshold.IntactScan
