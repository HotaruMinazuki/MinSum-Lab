import TrimHold

namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dilate
variable {m : Model} {h : Log} {t n k : Nat} {ps : List Pool} {ins : Nat → IDs}

theorem quiet_hold {w : Nat → Nat → Nat}
    (quiet : Quiet (t+n) ps)
    (silent : ∀ j, t ≤ j → j<t+n → ins j=[] ∧ cut (w j) ps=ps) (r : Nat) :
    hold w ins t ps (n+r) = hold w ins (t+n) ps r := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have still : Quiet (t+1) ps := by intro p hp; have := quiet p hp; omega
    obtain ⟨none,same⟩ := silent t (Nat.le_refl _) (by omega)
    rw [Nat.succ_add,hold,none,same,idle _ still]
    have eq : t+(n+1)=t+1+n := by omega
    rw [eq] at quiet ⊢
    exact ih quiet (fun j lo hi => silent j (by omega) (by omega))

theorem hold_block (pos : 0<k) (st : Inv m t h (cut (m.price t) ps))
    (arr : Arrival m t (ins t)) (early : t<m.horizon) (good : Positive m) (r : Nat) :
    let z := execute (m.price t) t (ins t) (cut (m.price t) ps)
    hold (Scale.prices k m.price) (expand k ins) (t*k) (ps.map (pool k)) (k+r) =
      hold (Scale.prices k m.price) (expand k ins) ((t+1)*k) (z.pools.map (pool k)) r := by
  let n := k-1
  let u := t*k+1
  let z := execute (m.price t) t (ins t) (cut (m.price t) ps)
  have toEnd : u+n=(t+1)*k := by unfold u n; rw [Nat.succ_mul]; omega
  have remain : n+1=k := by unfold n; omega
  obtain ⟨act,late⟩ := after_action st arr early good
  have quiet : Quiet (u+n) (z.pools.map (pool k)) := by
    rw [toEnd]
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact Nat.mul_le_mul_right k (late _ ha)
  have no : ∀ j, u ≤ j → j < u+n → expand k ins j=[] ∧
      cut (Scale.prices k m.price j) (z.pools.map (pool k)) = z.pools.map (pool k) := by
    intro j lo hi
    rw [toEnd] at hi
    obtain ⟨eq,off⟩ := Scale.interior pos lo hi
    refine ⟨if_neg off,?_⟩
    have old : cut (m.price t) z.pools = z.pools := cut_stable act.fit
    rw [Scale.prices,eq,cut_map pos,old]
  have stretch := quiet_hold quiet no r
  rw [toEnd] at stretch
  have batch : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t pos]
  have scale : Scale.prices k m.price (t*k) = Scale.price k (m.price t) := by
    rw [Scale.prices,Nat.mul_div_cancel t pos]
  dsimp only
  rw [show k+r = (n+r)+1 by omega,hold,batch,scale,cut_map pos,execute_map pos]
  exact stretch

theorem hold_scale (pos : 0<k) (st : t<m.horizon → Inv m t h (cut (m.price t) ps))
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (good : Positive m) (stop : t+n ≤ m.horizon) :
    hold (Scale.prices k m.price) (expand k ins) (t*k) (ps.map (pool k)) (n*k) =
      (hold m.price ins t ps n).map (pool k) := by
  induction n generalizing h t ps with
  | zero => simp [hold,Scale.pad]
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := change (st early) (arrival t early) early good
    rw [show (n+1)*k=k+n*k by rw [Nat.succ_mul,Nat.add_comm],
      hold_block pos (st early) (arrival t early) early good,ih step.next (by omega),hold]

theorem boundary_scale {xs : List IDs} {w : Nat → Nat → Nat} {q : Nat}
    (nz : 0<q) (up : 0<k) (u : valid xs) (pos : Active xs w) (fall : Falling xs w) (le : n≤xs.length) :
    boundary xs (fun i x => w i x*k) (q*k) n = (boundary xs w q n).map (pool k) := by
  let m := (dynamic xs w fall).grid q nz
  have eq := hold_scale (m:=m) (h:=[]) (ps:=[]) (t:=0) (n:=n*q) up
    (fun _ => Inv.start m) (grid_input nz (dynamic_batches u)) (grid_active nz pos fall)
    (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right q le)
  have exactPrice : Scale.prices k m.price = fun j x => w (j/(q*k)) x*k := by
    funext j x
    change w (j/k/q) x * k = _
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm k q]
  rw [Nat.zero_mul,List.map_nil,Scale.expand_expand up,Nat.mul_assoc,exactPrice] at eq
  exact eq

theorem hold_seen {w v : Nat → Nat → Nat} {other : Nat → IDs}
    (seen : ∀ j, t≤j → j<t+n → ins j=other j ∧ w j=v j) (ps : List Pool) :
    hold w ins t ps n=hold v other t ps n := by
  induction n generalizing t ps with
  | zero => rfl
  | succ n ih =>
    obtain ⟨arr,price⟩ := seen t (Nat.le_refl _) (by omega)
    rw [hold,hold,arr,price]
    exact ih (fun j lo hi => seen j (by omega) (by omega)) _

theorem boundary_seen {w v : Nat → Nat → Nat} {xs ys : List IDs} {q : Nat}
    (nz : 0<q) (same : xs.take n=ys.take n) (seen : ∀ i, i<n → w i = v i) :
    boundary xs w q n=boundary ys v q n := by
  apply hold_seen
  intro j _ hi
  have s := (Nat.div_lt_iff_lt_mul nz).mpr (show j<n*q by omega)
  exact ⟨by simp only [expand,get_prefix same _ s],seen _ s⟩

#print axioms hold_scale
#print axioms boundary_scale
#print axioms boundary_seen
end Ticket.Threshold.Changing
