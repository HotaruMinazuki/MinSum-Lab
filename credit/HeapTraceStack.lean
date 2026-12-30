import HeapTracePool

namespace Ticket.Machine.Leftist.Trace

def credit (s : Deck) := total (fun e : Cell => fund e.pool) s

theorem pass_credit (stop : Cell → Bool) (s : Deck) :
    total fund (pass stop s).1 + credit (pass stop s).2 = credit s := by
  induction s with
  | nil => rfl
  | cons h s ih =>
    rw [pass]
    split
    · simp
    · simp only [credit,total_cons] at ih ⊢
      omega

theorem prepend_credit (ps : List Pool) (s : Deck) :
    credit (prepend ps s) = total fund ps + credit s := by
  induction ps with
  | nil => simp [prepend]
  | cons b ps ih =>
    change fund b + credit (prepend ps s) = _
    rw [total_cons,ih,Nat.add_assoc]

theorem select_credit {s : Deck} (ok : Safe s) (t : Nat) (p : Nat → Nat) (fresh : IDs) :
    Account (gathering t fresh (pass (quiet t) s).1) (credit s + 2*ticket fresh)
      (reserve (select t p fresh s).1 + credit (select t p fresh s).2) := by
  let front := pass (quiet t) s
  let a := gather t fresh front.1
  let stop := outside (Stack.gate a.economic p t)
  let tail := pass stop front.2
  have one : total fund front.1 + credit front.2 = credit s := pass_credit _ _
  have two : total fund tail.1 + credit tail.2 = credit front.2 := pass_credit _ _
  have work : Account (gathering t fresh front.1) (total fund front.1 + 2*ticket fresh)
      (reserve a) := gather_bill (pass_safe _ ok).1 _ _
  have moved : reserve (select t p fresh s).1 = reserve a + total fund tail.1 := by
    change space a.pool + total fund (a.idle ++ tail.1) + required a = _
    rw [total_join,reserve]
    omega
  rw [moved]
  change Account _ _ (reserve a + total fund tail.1 + credit tail.2)
  apply work.relax <;> omega

def updating (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) :=
  gathering t fresh (pass (quiet t) s).1 ++ emitting (select t p fresh s).1 p t

theorem update_bill {s : Deck} (ok : Safe s) (t : Nat) (p : Nat → Nat) (fresh : IDs) :
    Account (updating t p fresh s) (credit s + 2*ticket fresh)
      (credit (update t p fresh s)) ∧ Safe (update t p fresh s) := by
  obtain ⟨agree,_,safe⟩ := select_eq ok t p fresh
  refine ⟨?_,prepend_safe (emit_valid agree p t) safe⟩
  rw [update,prepend_credit]
  exact (select_credit ok t p fresh).thenDo
    ((emit_bill agree.heap agree.valid p t).pad _)

def rotating (p : Nat → Nat) (t n : Nat) (h : Cell) (s : Deck) :=
  if h.pool.root.due ≤ t ∧ clear h.pool.rest then
    let d := window t n s
    if 0 < d then
      let w := total p h.pool.main.xs
      if w = 0 then []
      else if 0 < (d-1)/w then [] else updating t p [] (h::s)
    else updating t p [] (h::s)
  else updating t p [] (h::s)

def picking (p : Nat → Nat) (t n : Nat) (s : Deck) :=
  if 0 < window t n s then []
  else match s with
    | [] => updating t p [] []
    | h::rest => rotating p t n h rest

def HopOK {n : Nat} (s : Deck) (log : Log) (h : Hop n) :=
  Account log (credit s) (credit h.after) ∧ Safe h.after

theorem one_bill {s : Deck} {n : Nat} (ok : Safe s) (t : Nat)
    (p : Nat → Nat) (more : 0 < n) :
    HopOK s (updating t p [] s) (one p t s n more) := update_bill ok t p []

theorem leaf_credit (h : Cell) (s : Deck) (xs : IDs) (w d : Nat) :
    credit (push (leaf xs w d) s) ≤ credit (h::s) := by
  change 0+2+credit s ≤ space h.pool.rest + 2 + credit s
  omega

theorem archive_credit (h : Cell) (s : Deck) (xs : IDs) (d : Nat) :
    credit (zeroDeck d xs s) ≤ credit (h::s) := by
  rw [zeroDeck]
  split
  · change credit s ≤ fund h.pool + credit s
    omega
  · exact leaf_credit _ _ _ _ _

theorem rotate_bill {h : Cell} {s : Deck} {n : Nat} (ok : Safe (h::s))
    (t : Nat) (p : Nat → Nat) (more : 0 < n) :
    HopOK (h::s) (rotating p t n h s) (rotate p t h s n more) := by
  have standard := one_bill ok t p more
  have tail := (List.forall_mem_cons.mp ok).2
  by_cases ready : h.pool.root.due ≤ t ∧ clear h.pool.rest
  · by_cases alone : 0 < window t n s
    · by_cases zero : total p h.pool.main.xs = 0
      · simp only [rotating,rotate,if_pos ready,if_pos alone,dif_pos alone,
          if_pos zero,dif_pos zero]
        exact ⟨skip (archive_credit _ _ _ _),zero_safe _ _ tail⟩
      · by_cases many : 0 < (window t n s-1)/total p h.pool.main.xs
        · simp only [rotating,rotate,if_pos ready,if_pos alone,dif_pos alone,if_neg zero,
            dif_neg zero,if_pos many,dif_pos many]
          exact ⟨skip (leaf_credit _ _ _ _ _),push_safe True.intro tail⟩
        · simp only [rotating,rotate,if_pos ready,if_pos alone,dif_pos alone,if_neg zero,
            dif_neg zero,if_neg many,dif_neg many]
          exact standard
    · simp only [rotating,rotate,if_pos ready,if_neg alone,dif_neg alone]
      exact standard
  · simp only [rotating,rotate,if_neg ready]
    exact standard

theorem pick_bill {s : Deck} {n : Nat} (ok : Safe s) (t : Nat)
    (p : Nat → Nat) (more : 0 < n) :
    HopOK s (picking p t n s) (pick p t n more s) := by
  by_cases wait : 0 < window t n s
  · simp only [picking,pick,if_pos wait,dif_pos wait]
    exact ⟨keep _,ok⟩
  · simp only [picking,pick,if_neg wait,dif_neg wait]
    cases s with
    | nil => exact one_bill ok _ _ _
    | cons h s => exact rotate_bill ok _ _ _

def skipping (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) : Log :=
  if more : 0 < n then
    let h := pick p t n more s
    picking p t n s ++ skipping p (t+h.ticks) h.after (n-h.ticks)
  else []
termination_by n
decreasing_by
  have shrinks (v : Hop n) : n-v.ticks < n := by
    have := v.pos
    have := v.cap
    omega
  exact shrinks _

theorem skip_bill {s : Deck} (ok : Safe s) (t : Nat) (p : Nat → Nat) (n : Nat) :
    Account (skipping p t s n) (credit s) (credit (Leftist.skip p t s n)) ∧
      Safe (Leftist.skip p t s n) := by
  induction n using Nat.strongRecOn generalizing t s with
  | ind n ih =>
    rw [skipping,Leftist.skip]
    by_cases more : 0 < n
    · rw [dif_pos more,dif_pos more]
      let h := pick p t n more s
      obtain ⟨first,safe⟩ := pick_bill ok t p more
      have few : n-h.ticks < n := by have := h.pos; omega
      obtain ⟨tail,valid⟩ := ih _ few safe (t+h.ticks)
      exact ⟨first.thenDo tail,valid⟩
    · rw [dif_neg more,dif_neg more]
      exact ⟨keep _,ok⟩

def segment (p : Nat → Nat) (t : Nat) (fresh : IDs) (s : Deck) : Nat → Log
  | 0 => []
  | n+1 => updating t p fresh s ++ skipping p (t+1) (update t p fresh s) n

theorem block_bill {s : Deck} (ok : Safe s) (t : Nat) (fresh : IDs) (p : Nat → Nat)
    (n : Nat) : Account (segment p t fresh s n) (credit s + 2*ticket fresh)
      (credit (block p t fresh s n)) ∧ Safe (block p t fresh s n) := by
  cases n with
  | zero => exact ⟨skip (Nat.le_add_right _ _),ok⟩
  | succ n =>
    obtain ⟨first,safe⟩ := update_bill ok t p fresh
    obtain ⟨tail,valid⟩ := skip_bill safe (t+1) p n
    exact ⟨first.thenDo tail,valid⟩

#print axioms select_credit
#print axioms update_bill
#print axioms pick_bill
#print axioms skip_bill
#print axioms block_bill
end Ticket.Machine.Leftist.Trace

