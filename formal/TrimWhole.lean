import TrimDevice
import IntactPath
import WholeRepresentative

/-! Whole batches and old files survive as indivisible groups despite
changes of price, including a drop all the way to zero. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dyadic

variable {m : Model} {t n q : Nat} {h : Log} {ps : List Pool} {ins : Nat → IDs}
  {xs : List IDs} {w : Nat → Nat → Nat}

theorem keeps {b : IDs} (st : Inv m t h (cut (m.price t) ps))
    (input : Arrival m t b) (early : t<m.horizon) (pos : Positive m) :
    Whole.Merge (output (fs ps)) b
      (output (fs (execute (m.price t) t b (cut (m.price t) ps)).pools)) := by
  let old := cut (m.price t) ps
  have nd : (b++ids (fs old)).Nodup := by
    apply contents_unique
    intro x
    rw [st.counted input x]
    split <;> omega
  have alive : b ≠ [] → 0 < total (m.price t) b := by
    intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.lt_of_lt_of_le (pos t early x (Nat.le_of_eq (input.here hx))) (total_mem _ hx)
  have first := accept_ok st.past input early st.fit nd alive
  obtain ⟨second,_⟩ := wake_ok first.fit early (first.unique nd)
  let z := execute (m.price t) t b old
  have step : Action m h t b old z := first.then second
  let s : Store := ⟨old,[]⟩
  let r : Store := ⟨z.pools,[]⟩
  have a : (advance (m.price t) t b s).store=r := pure_advance alive _ _
  have sf : s.frame.flatten=ids (fs old) := IntactScan.flatten s
  have rf : r.frame.flatten=ids (fs z.pools) := IntactScan.flatten r
  have nn : (b++s.frame.flatten).Nodup := by rw [sf]; exact nd
  have perm : r.frame.flatten.Perm (b++s.frame.flatten) := by
    rw [rf,sf]
    exact step.inventory
  have one : Whole.Merge s.frame b r.frame := by
    refine ⟨IntactScan.inherited a nn perm,?_,perm⟩
    intro f hf
    change f ∈ output (fs z.pools) at hf
    obtain ⟨box,hb,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,_,_,ok⟩ := step.fit.boxes box hb
    exact ok.not_empty
  change Whole.Merge (output (fs (cut (m.price t) ps))) b (output (fs z.pools)) at one
  rw [output_cut] at one
  exact one

theorem rest_whole {A : Path.Frame} {b : IDs}
    (arr : ∀ i, i<m.horizon → Arrival m i (ins i)) (pos : Positive m)
    (st : t<m.horizon → Inv m t h (cut (m.price t) ps))
    (stop : t+n≤m.horizon) (blank : ∀ i, t≤i → i<t+n → ins i=[])
    (first : Whole.Merge A b (output (fs ps))) :
    Whole.Merge A b (output (fs (hold m.price ins t ps n))) := by
  induction n generalizing t h ps with
  | zero => exact first
  | succ n ih =>
    have hi : t<m.horizon := by omega
    have now := keeps (st hi) (arr _ hi) hi pos
    have step := change (st hi) (arr _ hi) hi pos
    have join : Whole.Merge A b
        (output (fs (execute (m.price t) t (ins t) (cut (m.price t) ps)).pools)) := by
      rw [blank t (Nat.le_refl _) (by omega)] at now ⊢
      exact first.blank now
    exact ih step.next (by omega) (fun i lo high => blank i (by omega) (by omega)) join

theorem interval (nz : 0<q) (u : valid xs) (act : Active xs w)
    (fall : Falling xs w) (hi : n<xs.length) :
    Whole.Merge (output (fs (boundary xs w q n))) (Raw.get xs n)
      (output (fs (boundary xs w q (n+1)))) := by
  let m := (dynamic xs w fall).grid q nz
  let ins := expand q (Raw.get xs)
  have pos : Positive m := grid_active nz act fall
  have arr : ∀ j, j<m.horizon → Arrival m j (ins j) := grid_input nz (dynamic_batches u)
  have start : n*q<m.horizon := Nat.mul_lt_mul_of_pos_right hi nz
  have finish : (n+1)*q≤m.horizon := Nat.mul_le_mul_right q hi
  rw [Nat.succ_mul] at finish
  obtain ⟨h,st⟩ := hold_ok (t:=0) (n:=n*q) (ps:=[]) arr pos (Inv.start m)
    (by rw [Nat.zero_add]; exact start)
  rw [Nat.zero_add] at st
  have now := keeps st (arr _ start) start pos
  have step := change st (arr _ start) start pos
  have blank : ∀ j, n*q+1 ≤ j → j<n*q+1+(q-1) → ins j=[] := by
    intro j low high
    apply expanded_silent
    conv => lhs; rw [show j = n*q+(j-n*q) by omega]
    rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have result := rest_whole arr pos step.next (by omega) blank now
  have key : ins (n*q)=Raw.get xs n := by simp [ins,expand,Nat.mul_div_cancel _ nz]
  conv at result => arg 2; rw [key]
  rw [boundary,boundary,Nat.succ_mul,hold_add,Nat.zero_add]
  conv => rhs; arg 1; arg 1; arg 5; rw [show q=q-1+1 by omega]
  exact result

#print axioms keeps
#print axioms rest_whole
#print axioms interval
end Ticket.Threshold.Changing
