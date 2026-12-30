import Width
import WholeRouted

/-! Stronger width bound. Charge each published file to a different
arrival step which still owns a current key. -/
namespace Ticket.Dyadic.Latest
open Machine Machine.Raw LSM LSM.Discard LSM.Surface

def head (k : Schema) (u f : IDs) := (f.find? (current k u)).getD 0

theorem active {k : Schema} {xs : List IDs} {obs : Answers} (u : valid xs)
    (ord : LSM.Ordered k xs) {i : Nat} (hi : i < xs.length) {f : IDs}
    (hf : f ∈ Path.view (output k xs obs) i) :
    let x := head k (arrived xs i) f
    x ∈ arrived xs i ∧ Fresh k (arrived xs i) x ∧ x ∈ payload k f := by
  have sub := view_sub (certified u ord obs).1 hi f hf
  rw [output,LSM.Discard.collect,view_scan,Nat.zero_add] at hf
  obtain ⟨_,x,hx,xf,live⟩ := mem.mp hf
  unfold head
  cases h : f.find? (current k (arrived xs i)) with
  | none => exact False.elim (List.find?_eq_none.mp h x xf (decide_eq_true ⟨hx,live⟩))
  | some y =>
    have present : y ∈ arrived xs i ∧ Fresh k (arrived xs i) y :=
      of_decide_eq_true (List.find?_some (p:=current k (arrived xs i)) h)
    exact ⟨present.1,present.2,mem_payload.mpr ⟨List.mem_of_find?_eq_some h,earlier sub present.2⟩⟩

def representative (k : Schema) (xs : List IDs) (i : Nat) (f : IDs) :=
  birth xs (head k (arrived xs i) f)

theorem from_different_batches {k : Schema} {xs : List IDs} (u : valid xs)
    (ord : LSM.Ordered k xs) (obs : Answers) {i : Nat} (hi : i < xs.length) :
    ((Path.view (output k xs obs) i).map (representative k xs i)).Nodup := by
  have legal := (certified u ord obs).1
  have unique : Path.Unique (Path.view (output k xs obs) i) := by
    have len : i < (output k xs obs).length := by rw [← legal.1]; exact hi
    rw [Path.view,List.getElem?_eq_getElem len]
    exact (legal.2 i len).1
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ unique
  intro a b ha hb diff eq
  let x := head k (arrived xs i) a
  let y := head k (arrived xs i) b
  obtain ⟨xu,_,xa⟩ := active u ord hi ha
  obtain ⟨_,_,yb⟩ := active u ord hi hb
  have le : birth xs x ≤ i := (in_universe hi).mp xu
  have born := at_birth u (Nat.lt_of_le_of_lt le hi)
  have rt := Surface.latest ord u obs
  have same := rt.batches _ _ le hi a ha b hb
    ⟨x,(born x).mpr rfl,xa⟩ ⟨y,(born y).mpr (Eq.symm eq),yb⟩
  exact diff (same ▸ Path.Same.refl _)

theorem by_batch {k : Schema} {xs : List IDs} (u : valid xs)
    (ord : LSM.Ordered k xs) (obs : Answers) {i : Nat} (hi : i < xs.length)
    (steps : IDs) (bound : ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x → birth xs x ∈ steps) :
    (Path.view (output k xs obs) i).length ≤ steps.length := by
  have nd := from_different_batches u ord obs hi
  have comp := support (f:=fun _ => 1) (g:=fun _ => 1) (b:=steps) nd (by
    intro t h _
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    obtain ⟨xu,live,_⟩ := active u ord hi hf
    exact ⟨bound _ xu live,Nat.le_refl _⟩)
  simpa only [ones,List.length_map] using comp

#print axioms Ticket.Dyadic.Latest.active
#print axioms Ticket.Dyadic.Latest.from_different_batches
#print axioms Ticket.Dyadic.Latest.by_batch
end Ticket.Dyadic.Latest
