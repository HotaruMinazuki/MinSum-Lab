import TSRefine

namespace Ticket.Threshold.Dilate
open Machine Machine.Raw

variable {w : Nat → Nat} {t n k : Nat} {ins : Nat → IDs} {ps : List Pool}

def Quiet (endTime : Nat) (ps : List Pool) := ∀ p ∈ ps, endTime ≤ p.wake

theorem idle_wake (quiet : Quiet (t+1) ps) : wake t ps=⟨ps,[]⟩ := by
  rw [wake]
  cases eq : order ps with
  | nil => rfl
  | cons p tail =>
    have later := quiet p ((order_cons eq).1.mem_iff.mpr List.mem_cons_self)
    simp [show p.wake≠t by omega]

theorem idle (w : Nat → Nat) (quiet : Quiet (t+1) ps) : execute w t [] ps=⟨ps,[]⟩ := by
  simp [execute,accept,idle_wake quiet,combine,addMarks]

theorem quiet_play (quiet : Quiet (t+n) ps)
    (none : ∀ j, t ≤ j → j < t+n → ins j=[]) (r : Nat) :
    play w ins t ps (n+r) = List.replicate n (output (fs ps)) ++
      play w ins (t+n) ps r := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have silent : Quiet (t+1) ps := by intro p hp; have := quiet p hp; omega
    rw [Nat.succ_add,play,none t (Nat.le_refl _) (by omega),idle _ silent,
      List.replicate_succ,List.cons_append]
    have eq : t+(n+1)=t+1+n := by omega
    rw [eq] at quiet ⊢
    exact congrArg (List.cons _) (ih quiet (fun j lo hi => none j (by omega) (by omega)))

theorem next_quiet {m : Model} {h : Log} (_pos : 0<k) (st : OK m h (t+1) ps) :
    Quiet ((t+1)*k) (ps.map (pool k)) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact Nat.mul_le_mul_right k (st _ ha).wake

theorem play_block (pos : 0<k)
    (quiet : Quiet ((t+1)*k) ((execute w t (ins t) ps).pools.map (pool k))) (r : Nat) :
    play (Scale.price k w) (expand k ins) (t*k) (ps.map (pool k)) (k+r) =
      List.replicate k (output (fs (execute w t (ins t) ps).pools)) ++
      play (Scale.price k w) (expand k ins) ((t+1)*k)
        ((execute w t (ins t) ps).pools.map (pool k)) r := by
  let n := k-1
  let u := t*k+1
  let next := (execute w t (ins t) ps).pools
  have toEnd : u+n=(t+1)*k := by unfold u n; rw [Nat.succ_mul]; omega
  have remain : n+1=k := by unfold n; omega
  have no : ∀ j, u ≤ j → j < u+n → expand k ins j=[] := by
    intro j lo hi
    rw [toEnd] at hi
    exact if_neg (Scale.interior pos lo hi).2
  have stretch := quiet_play (w:=Scale.price k w) (ps:=next.map (pool k))
    (show Quiet (u+n) _ by rw [toEnd]; exact quiet) no r
  rw [toEnd,files,out_map] at stretch
  have batch : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t pos]
  have rep : List.replicate k (output (fs next)) =
      output (fs next) :: List.replicate n (output (fs next)) := by
    rw [← remain,List.replicate_succ]
  rw [show k+r = (n+r)+1 by omega,play,batch,execute_map pos]
  change output (fs (next.map (pool k))) ::
    play (Scale.price k w) (expand k ins) u (next.map (pool k)) (n+r) = _
  rw [files,out_map,stretch,rep,List.cons_append]

theorem play_scale {m : Model} {h : Log} (pos : 0<k) (st : Inv m t h ps)
    (fixed : ∀ j, m.price j=w)
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (good : ∀ j, j<m.horizon → ins j≠[] → 0<total w (ins j))
    (stop : t+n ≤ m.horizon) :
    play (Scale.price k w) (expand k ins) (t*k) (ps.map (pool k)) (n*k) =
      Scale.pad k (play w ins t ps n) := by
  induction n generalizing h t ps with
  | zero => simp [play,Scale.pad]
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := transition st (arrival t early) early
      (fun i j => (fixed i).trans (fixed j).symm)
      (by rw [fixed]; exact good t early)
    rw [fixed t] at step
    rw [show (n+1)*k=k+n*k by rw [Nat.succ_mul,Nat.add_comm],
      play_block pos (next_quiet pos step.next.fit),ih step.next (by omega),play]
    rfl

end Ticket.Threshold.Dilate

namespace Ticket.Threshold
open Machine Machine.Raw

theorem controller_scale {xs : List IDs} {w : Nat → Nat} {q k : Nat}
    (nz : 0<q) (up : 0<k) (uniq : valid xs) (pos : positive xs w) :
    controller xs (fun x => w x*k) (q*k)=controller xs w q := by
  let m := (fixed xs w).grid q nz
  have eq := Dilate.play_scale (m:=m) (w:=w) (n:=xs.length*q) up (Inv.start m)
    (fun _ => rfl) (grid_input nz (fixed_batches uniq))
    (fun _ stop => expand_positive pos nz stop)
    (by simp [m,fixed,Path.Input.grid,Path.Input.fixed])
  rw [Nat.zero_mul,List.map_nil,Scale.expand_expand up,Nat.mul_assoc] at eq
  change controller xs (Scale.price k w) (q*k)=_
  rw [controller,controller,eq]
  exact Scale.sample_pad up _ q 0 xs.length

#print axioms Dilate.play_scale
#print axioms controller_scale
end Ticket.Threshold
