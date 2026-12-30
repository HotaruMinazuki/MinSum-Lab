import TSExact
import Fractional

namespace Ticket.Threshold.Cursor
open Machine Machine.Raw

def finish (w : Nat → Nat) (ins : Nat → IDs) (t : Nat) (s : Store) : Nat → Store
  | 0 => s
  | n+1 => finish w ins (t+1) (advance w t (ins t) s).store n

def point (xs : List IDs) (w : Nat → Nat) (q i : Nat) :=
  finish w (expand q (Raw.get xs)) 0 start (i*q)

variable {w v : Nat → Nat} {ins other : Nat → IDs} {t n k q : Nat} {s : Store}

theorem finish_add (w : Nat → Nat) (ins : Nat → IDs) (t : Nat) (s : Store) (n r : Nat) :
    finish w ins t s (n+r)=finish w ins (t+n) (finish w ins t s n) r := by
  induction n generalizing t s with
  | zero => simp [finish]
  | succ n ih =>
    rw [Nat.succ_add,finish,finish,ih,show t+1+n=t+n.succ by omega]

theorem finish_seen
    (same : ∀ j, t≤j → j<t+n → ins j=other j ∧ ∀ x ∈ ins j, w x=v x) (s : Store) :
    finish w ins t s n=finish v other t s n := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨arr,seen⟩ := same t (Nat.le_refl _) (by omega)
    rw [finish,finish,← arr,same_advance seen]
    exact ih (fun j lo hi => same j (by omega) (by omega)) _

theorem finish_view (w : Nat → Nat) (ins : Nat → IDs) (t : Nat) (s : Store)
    (len : 0<n) {r : Nat} (enough : n≤r) :
    (finish w ins t s n).frame=Path.view (replay w ins t s r) (n-1) := by
  induction n generalizing t s r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [finish,replay]
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_sub_one,Path.view_succ]
        exact ih _ _ (by omega) (by omega)

theorem point_view {xs : List IDs} (nz : 0<q) (within : n<xs.length) :
    (point xs w q (n+1)).frame = Path.view (online xs w q) n := by
  rw [online,Path.sample_endpoint nz within]
  exact finish_view _ _ _ _ (Nat.mul_pos (Nat.succ_pos _) nz)
    (Nat.mul_le_mul_right q within)

theorem quiet_finish (quiet : Dilate.Quiet (t+n) s.pools)
    (silent : ∀ j, t≤j → j<t+n → ins j=[]) : finish w ins t s n=s := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have early : Dilate.Quiet (t+1) s.pools := by
      intro p hp
      have tm := quiet p hp
      omega
    rw [finish,silent t (Nat.le_refl _) (by omega),Dilate.idle_store _ early]
    exact ih (by rw [show t+1+n=t+(n+1) by omega]; exact quiet)
      (fun j lo hi => silent j (by omega) (by omega))

theorem finish_block (up : 0<k)
    (quiet : Dilate.Quiet ((t+1)*k) ((advance w t (ins t) s).store.pools.map (Dilate.pool k))) :
    finish (Scale.price k w) (expand k ins) (t*k) (Dilate.store k s) k =
      Dilate.store k (advance w t (ins t) s).store := by
  let n := k-1
  let u := t*k+1
  let next := (advance w t (ins t) s).store
  have toEnd : u+n=(t+1)*k := by unfold u n; rw [Nat.succ_mul]; omega
  have no : ∀ j, u ≤ j → j < u+n → expand k ins j=[] := by
    intro j lo hi
    rw [toEnd] at hi
    exact if_neg (Scale.interior up lo hi).2
  have stretch := quiet_finish (w:=Scale.price k w) (s:=Dilate.store k next)
    (show Dilate.Quiet (u+n) _ by rw [toEnd]; exact quiet) no
  have batch : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t up]
  have startEq : finish (Scale.price k w) (expand k ins) (t*k) (Dilate.store k s) k =
      finish (Scale.price k w) (expand k ins) (t*k) (Dilate.store k s) (n+1) :=
    congrArg _ (by unfold n; omega)
  rw [startEq,finish,batch,Dilate.advance_map up]
  exact stretch

theorem finish_scale {m : Model} {h : Log} (up : 0<k) (st : Stable m t h s)
    (fixed : ∀ j, m.price j=w)
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (stop : t+n ≤ m.horizon) :
    finish (Scale.price k w) (expand k ins) (t*k) (Dilate.store k s) (n*k) =
      Dilate.store k (finish w ins t s n) := by
  induction n generalizing h t s with
  | zero => simp [finish]
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := advance_ok st (arrival t early) early
      (fun i j => (fixed i).trans (fixed j).symm)
    rw [fixed t] at step
    rw [show (n+1)*k=k+n*k by rw [Nat.succ_mul,Nat.add_comm],finish_add,
      finish_block up (Dilate.next_quiet up step.state.fit),← Nat.succ_mul,
      ih step.state (by omega),finish]

theorem point_scale {xs : List IDs} (nz : 0<q) (up : 0<k) (uniq : valid xs)
    (le : n ≤ xs.length) :
    point xs (Scale.price k w) (q*k) n=Dilate.store k (point xs w q n) := by
  let m := (fixed xs w).grid q nz
  have eq := finish_scale (m:=m) (w:=w) (n:=n*q) up (Stable.start m)
    (fun _ => rfl) (grid_input nz (fixed_batches uniq))
    (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right q le)
  rw [Nat.zero_mul,Scale.expand_expand up,Nat.mul_assoc] at eq
  exact eq

#print axioms point_view
#print axioms finish_scale
#print axioms point_scale
end Ticket.Threshold.Cursor
