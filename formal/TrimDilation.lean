import TrimScale

namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dilate

variable {m : Model} {h : Log} {t n k : Nat} {ps : List Pool}
  {ins : Nat → IDs}

theorem drive_block (pos : 0<k) (st : Inv m t h (cut (m.price t) ps))
    (arr : Arrival m t (ins t)) (early : t<m.horizon) (good : Positive m) (r : Nat) :
    let z := execute (m.price t) t (ins t) (cut (m.price t) ps)
    drive (Scale.prices k m.price) (expand k ins) (t*k) (ps.map (pool k)) (k+r) =
      List.replicate k (output (fs z.pools)) ++
      drive (Scale.prices k m.price) (expand k ins) ((t+1)*k) (z.pools.map (pool k)) r := by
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
  have stretch := quiet_drive quiet no r
  rw [toEnd,Dilate.files,out_map] at stretch
  have batch : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t pos]
  have rep : List.replicate k (output (fs z.pools)) =
      output (fs z.pools) :: List.replicate n (output (fs z.pools)) := by
    rw [← remain,List.replicate_succ]
  have scale : Scale.prices k m.price (t*k) = Scale.price k (m.price t) := by
    rw [Scale.prices,Nat.mul_div_cancel t pos]
  dsimp only
  rw [show k+r = (n+r)+1 by omega,drive,batch,scale,cut_map pos,execute_map pos]
  change output (fs (z.pools.map (pool k))) ::
    drive (Scale.prices k m.price) (expand k ins) u (z.pools.map (pool k)) (n+r) =
      List.replicate k (output (fs z.pools)) ++ _
  rw [Dilate.files,out_map,stretch,rep,List.cons_append]

theorem drive_scale (pos : 0<k) (st : t<m.horizon → Inv m t h (cut (m.price t) ps))
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (good : Positive m) (stop : t+n ≤ m.horizon) :
    drive (Scale.prices k m.price) (expand k ins) (t*k) (ps.map (pool k)) (n*k) =
      Scale.pad k (drive m.price ins t ps n) := by
  induction n generalizing h t ps with
  | zero => simp [drive,Scale.pad]
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := change (st early) (arrival t early) early good
    rw [show (n+1)*k=k+n*k by rw [Nat.succ_mul,Nat.add_comm],
      drive_block pos (st early) (arrival t early) early good,ih step.next (by omega),drive]
    rfl

theorem grid_active {xs : List IDs} {w : Nat → Nat → Nat} {q : Nat}
    (nz : 0<q) (pos : Active xs w) (fall : Falling xs w) :
    Positive ((dynamic xs w fall).grid q nz) := by
  intro i hi x hx
  have before : i/q < xs.length := (Nat.div_lt_iff_lt_mul nz).mpr hi
  exact pos _ before _ ((in_universe before).mpr ((Nat.le_div_iff_mul_le nz).mpr hx))

theorem scale {xs : List IDs} {w : Nat → Nat → Nat} {q : Nat}
    (nz : 0<q) (up : 0<k) (u : valid xs) (pos : Active xs w) (fall : Falling xs w) :
    online xs (fun i x => w i x*k) (q*k) = online xs w q := by
  let m := (dynamic xs w fall).grid q nz
  have eq := drive_scale (m:=m) (h:=[]) (ps:=[]) (t:=0) (n:=xs.length*q) up
    (fun _ => Inv.start m) (grid_input nz (dynamic_batches u)) (grid_active nz pos fall)
    (by simp [m,dynamic,Path.Input.grid])
  have exactPrice : Scale.prices k m.price = fun j x => w (j/(q*k)) x*k := by
    funext j x
    change w (j/k/q) x * k = _
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm k q]
  rw [Nat.zero_mul,List.map_nil,Scale.expand_expand up,Nat.mul_assoc,exactPrice] at eq
  rw [online,online,eq]
  exact Scale.sample_pad up _ q 0 xs.length

#print axioms drive_block
#print axioms drive_scale
#print axioms scale
end Ticket.Threshold.Changing
