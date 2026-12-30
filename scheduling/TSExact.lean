import TSStretch

namespace Ticket.Threshold.Dilate
open Machine Machine.Raw

variable {w : Nat → Nat} {t n k : Nat} {ins : Nat → IDs} {s : Store}

theorem quiet_replay (quiet : Quiet (t+n) s.pools)
    (none : ∀ j, t ≤ j → j < t+n → ins j=[]) (r : Nat) :
    replay w ins t s (n+r) = List.replicate n s.frame ++ replay w ins (t+n) s r := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have silent : Quiet (t+1) s.pools := by intro p hp; have := quiet p hp; omega
    rw [Nat.succ_add,replay,none t (Nat.le_refl _) (by omega),idle_store _ silent,
      List.replicate_succ,List.cons_append]
    have eq : t+(n+1)=t+1+n := by omega
    rw [eq] at quiet ⊢
    exact congrArg (List.cons _) (ih quiet (fun j lo hi => none j (by omega) (by omega)))

theorem replay_block (pos : 0<k)
    (quiet : Quiet ((t+1)*k) ((advance w t (ins t) s).store.pools.map (pool k))) (r : Nat) :
    replay (Scale.price k w) (expand k ins) (t*k) (store k s) (k+r) =
      List.replicate k (advance w t (ins t) s).store.frame ++
      replay (Scale.price k w) (expand k ins) ((t+1)*k)
        (store k (advance w t (ins t) s).store) r := by
  let n := k-1
  let u := t*k+1
  let next := (advance w t (ins t) s).store
  have toEnd : u+n=(t+1)*k := by unfold u n; rw [Nat.succ_mul]; omega
  have remain : n+1=k := by unfold n; omega
  have no : ∀ j, u ≤ j → j < u+n → expand k ins j=[] := by
    intro j lo hi
    rw [toEnd] at hi
    exact if_neg (Scale.interior pos lo hi).2
  have stretch := quiet_replay (w:=Scale.price k w) (s:=store k next)
    (show Quiet (u+n) _ by rw [toEnd]; exact quiet) no r
  rw [toEnd,frame_store] at stretch
  have batch : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t pos]
  have rep : List.replicate k next.frame =
      next.frame :: List.replicate n next.frame := by
    rw [← remain,List.replicate_succ]
  rw [show k+r = (n+r)+1 by omega,replay,batch,advance_map pos]
  change (store k next).frame ::
    replay (Scale.price k w) (expand k ins) u (store k next) (n+r) = _
  rw [frame_store,stretch,rep,List.cons_append]

theorem replay_scale {m : Model} {h : Log} (pos : 0<k) (st : Stable m t h s)
    (fixed : ∀ j, m.price j=w)
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (stop : t+n ≤ m.horizon) :
    replay (Scale.price k w) (expand k ins) (t*k) (store k s) (n*k) =
      Scale.pad k (replay w ins t s n) := by
  induction n generalizing h t s with
  | zero => simp [replay,Scale.pad]
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := advance_ok st (arrival t early) early
      (fun i j => (fixed i).trans (fixed j).symm)
    rw [fixed t] at step
    rw [show (n+1)*k=k+n*k by rw [Nat.succ_mul,Nat.add_comm],
      replay_block pos (next_quiet pos step.state.fit),ih step.state (by omega),replay]
    rfl

end Ticket.Threshold.Dilate

namespace Ticket.Threshold
open Machine Machine.Raw

theorem online_scale {xs : List IDs} {w : Nat → Nat} {q k : Nat}
    (nz : 0<q) (up : 0<k) (uniq : valid xs) :
    online xs (fun x => w x*k) (q*k)=online xs w q := by
  let m := (fixed xs w).grid q nz
  have eq := Dilate.replay_scale (m:=m) (w:=w) (n:=xs.length*q) up (Stable.start m)
    (fun _ => rfl) (grid_input nz (fixed_batches uniq))
    (by simp [m,fixed,Path.Input.grid,Path.Input.fixed])
  rw [Nat.zero_mul,Scale.expand_expand up,Nat.mul_assoc] at eq
  change online xs (Scale.price k w) (q*k)=_
  rw [show Dilate.store k ⟨[],[]⟩=start by rfl] at eq
  rw [online,online,eq]
  exact Scale.sample_pad up _ q 0 xs.length

theorem rational_causal {xs ys : List IDs} {w v : Nat → Nat} {q d n : Nat}
    (lp : 0<q) (rp : 0<d) (u : valid xs) (r : valid ys)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (seen : ∀ x ∈ (xs.take n).flatten, w x*d=v x*q) :
    (online xs w q).take n=(online ys v d).take n := by
  rw [← online_scale lp rp u,← online_scale rp lp r,Nat.mul_comm d q]
  exact online_causal (Nat.mul_pos lp rp) lh rh same seen

#eval online demo (fun x => amounts x*5) 15 == online demo amounts 3

#print axioms Dilate.replay_scale
#print axioms online_scale
#print axioms rational_causal
end Ticket.Threshold
