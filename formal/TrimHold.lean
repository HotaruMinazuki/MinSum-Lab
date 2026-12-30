import TrimSpan

/-! A complete price row applies to every tick in a query. Shorten old
spans once at entry, then reuse the event driver until the next row. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def hold (w : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat) (ps : List Pool) :
    Nat → List Pool
  | 0 => ps
  | n+1 =>
    let z := execute (w t) t (ins t) (cut (w t) ps)
    hold w ins (t+1) z.pools n

def boundary (xs : List IDs) (p : Nat → Nat → Nat) (q i : Nat) :=
  hold (fun j => p (j/q)) (expand q (Raw.get xs)) 0 [] (i*q)

variable {m : Model} {h : Log} {t n q : Nat} {ps : List Pool} {ins : Nat → IDs}
  {xs : List IDs} {p : Nat → Nat → Nat}

theorem hold_add (w : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (ps : List Pool) (n r : Nat) :
    hold w ins t ps (n+r)=hold w ins (t+n) (hold w ins t ps n) r := by
  induction n generalizing t ps with
  | zero => simp [hold]
  | succ n ih =>
    rw [Nat.succ_add,hold,hold,ih,show t+1+n=t+n.succ by omega]

theorem hold_view (w : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (ps : List Pool) (len : 0<n) {r : Nat} (enough : n≤r) :
    output (fs (hold w ins t ps n))=Path.view (drive w ins t ps r) (n-1) := by
  induction n generalizing t ps r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [hold,drive]
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_sub_one,Path.view_succ]
        exact ih _ _ (by omega) (by omega)

theorem boundary_view (nz : 0<q) (within : n<xs.length) :
    output (fs (boundary xs p q (n+1))) = Path.view (online xs p q) n := by
  rw [online,Path.sample_endpoint nz within]
  exact hold_view _ _ _ _ (Nat.mul_pos (Nat.succ_pos _) nz)
    (Nat.mul_le_mul_right q within)

theorem hold_ok (arrival : ∀ j, j<m.horizon → Arrival m j (ins j)) (pos : Positive m)
    (st : Inv m t h (cut (m.price t) ps)) (stop : t+n<m.horizon) :
    ∃ g, Inv m (t+n) g (cut (m.price (t+n)) (hold m.price ins t ps n)) := by
  induction n generalizing t h ps with
  | zero => exact ⟨_,st⟩
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := change st (arrival t early) early pos
    rw [hold,show t+n.succ=t+1+n by omega]
    exact ih (step.next (by omega)) (by omega)

theorem pure_advance {w : Nat → Nat} {xs : IDs}
    (alive : xs≠[] → 0<total w xs) (t : Nat) (ps : List Pool) :
    (advance w t xs ⟨ps,[]⟩).store = ⟨(execute w t xs ps).pools,[]⟩ := by
  have present : entering w xs=xs ∧ deferred w xs []=[] := by
    by_cases zero : xs=[]
    · simp [entering,deferred,zero]
    · simp [entering,deferred,Nat.ne_of_gt (alive zero)]
  rw [advance,present.1,present.2,settle]
  split <;> rfl

theorem steady {w : Nat → Nat} (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (pos : Positive m) (st : Inv m t h (cut (m.price t) ps)) (len : 0<n)
    (stop : t+n ≤ m.horizon) (same : ∀ j, t ≤ j → j<t+n → m.price j=w) :
    Cursor.finish w ins t ⟨cut w ps,[]⟩ n=⟨hold m.price ins t ps n,[]⟩ := by
  induction n generalizing h t ps with
  | zero => omega
  | succ n ih =>
    have early : t<m.horizon := by omega
    have arr := arrival t early
    have first := same t (Nat.le_refl _) (by omega)
    have alive : ins t≠[] → 0<total (m.price t) (ins t) := by
      intro nonempty
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact Nat.lt_of_lt_of_le (pos t early x (Nat.le_of_eq (arr.here hx))) (total_mem _ hx)
    have step := change st arr early pos
    have stable := cut_stable (after_action st arr early pos).1.fit
    rw [Cursor.finish,hold,← first,pure_advance alive]
    by_cases more : 0<n
    · have tail := ih (step.next (by omega)) more (by omega)
        (fun j lo hi => same j (by omega) (by omega))
      rw [← first,stable] at tail
      exact tail
    · rw [show n=0 by omega]
      rfl

theorem advance_boundary (nz : 0<q) (u : valid xs) (act : Active xs p)
    (fall : Falling xs p) (inside : n<xs.length) :
    Cursor.step (p n) n q (Raw.get xs n) ⟨cut (p n) (boundary xs p q n),[]⟩ =
      ⟨boundary xs p q (n+1),[]⟩ := by
  let m := (dynamic xs p fall).grid q nz
  have ok := grid_active nz act fall
  have feed := grid_input nz (dynamic_batches (fall:=fall) u)
  have start : n*q<m.horizon := Nat.mul_lt_mul_of_pos_right inside nz
  obtain ⟨h,st⟩ := hold_ok (t:=0) (n:=n*q) (ps:=[]) feed ok (Inv.start m) (by rw [Nat.zero_add]; exact start)
  rw [Nat.zero_add] at st
  have tail := steady (w:=p n) feed ok st nz (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right q inside) (by
      intro j lo hi
      have low := (Nat.le_div_iff_mul_le nz).mpr lo
      rw [← Nat.succ_mul] at hi
      have high := (Nat.div_lt_iff_lt_mul nz).mpr hi
      change p (j/q)=p n
      rw [show j/q=n by omega])
  rw [Cursor.step_eq _ _ (Raw.get xs) _ nz,boundary,boundary,Nat.succ_mul,hold_add,Nat.zero_add]
  exact tail

#print axioms boundary_view
#print axioms steady
#print axioms advance_boundary
end Ticket.Threshold.Changing
