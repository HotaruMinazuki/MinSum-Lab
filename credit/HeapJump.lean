import HeapStack

namespace Ticket.Machine.Leftist
open Heap

def window (t n : Nat) : Deck → Nat
  | [] => n
  | h::_ => min (t+n) h.first - t

theorem window_eq (t n : Nat) (s : Deck) :
    window t n s = Stack.window t n (erase s) := by cases s <;> rfl

theorem window_le (t n : Nat) (s : Deck) : window t n s ≤ n := by
  rw [window_eq]
  exact Stack.window_le _ _ _

def leaf (xs : IDs) (w t : Nat) : Pool := ⟨⟨xs,w,t⟩,collect [],empty⟩

theorem leaf_eq (xs : IDs) (w t : Nat) :
    (leaf xs w t).bank = Jump.single xs w t := by simp [leaf,Pool.bank,drain,Jump.single]

theorem leaf_push (xs : IDs) (w t : Nat) (s : Deck) :
    erase (push (leaf xs w t) s) = Stack.push (Jump.single xs w t) (erase s) := by
  rw [push_eq (by exact True.intro),leaf_eq]

def zeroDeck (t : Nat) (xs : IDs) (s : Deck) :=
  if xs = [] then s else push (leaf xs 0 t) s

theorem zero_eq (t : Nat) (xs : IDs) (s : Deck) :
    erase (zeroDeck t xs s) = Stack.zeroDeck t xs (erase s) := by
  simp only [zeroDeck,Stack.zeroDeck]
  split
  · rfl
  · exact leaf_push _ _ _ _

theorem zero_safe (t : Nat) (xs : IDs) {s : Deck} (ok : Safe s) : Safe (zeroDeck t xs s) := by
  rw [zeroDeck]
  split
  · exact ok
  · exact push_safe True.intro ok

def clear : Heap → Bool
  | empty => true
  | node _ _ _ _ => false

theorem clear_iff (h : Heap) : clear h = true ↔ drain h = [] := by
  cases h <;> simp [clear,drain]

structure Hop (n : Nat) where
  ticks : Nat
  after : Deck
  pos : 0 < ticks
  cap : ticks ≤ n

def one (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) (more : 0 < n) : Hop n :=
  ⟨1,update t p [] s,Nat.zero_lt_one,more⟩

def rotate (p : Nat → Nat) (t : Nat) (h : Cell) (s : Deck)
    (n : Nat) (more : 0 < n) : Hop n :=
  if h.pool.root.due ≤ t ∧ clear h.pool.rest then
    let d := window t n s
    if alone : 0 < d then
      let w := total p h.pool.main.xs
      if zero : w = 0 then
        ⟨d,zeroDeck (t+d) h.pool.main.xs s,alone,window_le _ _ _⟩
      else
        let k := (d-1)/w
        if many : 0 < k then
          have enough : k*w ≤ d-1 := Nat.div_mul_le_self _ _
          ⟨k*w,push (leaf h.pool.main.xs w (t+k*w)) s,
            Nat.mul_pos many (Nat.pos_of_ne_zero zero),
            Nat.le_trans enough (Nat.le_trans (Nat.sub_le _ _) (window_le _ _ _))⟩
        else one p t (h::s) n more
    else one p t (h::s) n more
  else one p t (h::s) n more

def pick (p : Nat → Nat) (t n : Nat) (more : 0 < n) (s : Deck) : Hop n :=
  if sleep : 0 < window t n s then
    ⟨window t n s,s,sleep,window_le _ _ _⟩
  else match s with
    | [] => one p t [] n more
    | h::rest => rotate p t h rest n more

def EqualHop {n : Nat} (a : Hop n) (b : Stack.Hop n) :=
  a.ticks = b.ticks ∧ erase a.after = b.after ∧ Safe a.after

theorem one_eq {s : Deck} {t n : Nat} (good : Well t s) (clean : Ready [] (banks s))
    (p : Nat → Nat) (more : 0 < n) :
    EqualHop (one p t s n more) (Stack.one p t (erase s) n more) := by
  obtain ⟨eq,valid⟩ := update_eq good clean p
  exact ⟨rfl,eq,valid.valid⟩

theorem rotate_eq {h : Cell} {s : Deck} {t n : Nat}
    (good : Well t (h::s)) (clean : Ready [] (banks (h::s)))
    (p : Nat → Nat) (more : 0 < n) :
    EqualHop (rotate p t h s n more) (Stack.rotate p t h.erase (erase s) n more) := by
  have normal := one_eq good clean p more
  have tail := (List.forall_mem_cons.mp good.valid).2
  have rest : clear h.pool.rest = true ↔ h.erase.pool.rest = [] := clear_iff h.pool.rest
  have main : h.pool.main = h.erase.pool.main := rfl
  have root : h.pool.root = h.erase.pool.root := rfl
  have d := window_eq t n s
  by_cases ready : h.erase.pool.root.due ≤ t ∧ h.erase.pool.rest = []
  · by_cases alone : 0 < window t n s
    · have avail : 0 < Stack.window t n (erase s) := d ▸ alone
      by_cases zero : total p h.erase.pool.main.xs = 0
      · simp only [rotate,Stack.rotate,rest,root,main,if_pos ready,dif_pos alone,dif_pos avail,
          dif_pos zero,EqualHop,zero_eq]
        rw [d]
        exact ⟨rfl,rfl,zero_safe _ _ tail⟩
      · by_cases many : 0 < (window t n s-1)/total p h.erase.pool.main.xs
        · have large : 0 < (Stack.window t n (erase s)-1)/total p h.erase.pool.main.xs := by
            rwa [← d]
          simp only [rotate,Stack.rotate,rest,root,main,if_pos ready,dif_pos alone,dif_pos avail,
            dif_neg zero,dif_pos many,dif_pos large,EqualHop,leaf_push]
          rw [d]
          exact ⟨rfl,rfl,push_safe True.intro tail⟩
        · have small : ¬ 0 < (Stack.window t n (erase s)-1)/total p h.erase.pool.main.xs := by
            rwa [← d]
          simp only [rotate,Stack.rotate,rest,root,main,if_pos ready,dif_pos alone,dif_pos avail,
            dif_neg zero,dif_neg many,dif_neg small]
          exact normal
    · have off : ¬ 0 < Stack.window t n (erase s) := by rwa [← d]
      simp only [rotate,Stack.rotate,rest,root,if_pos ready,dif_neg alone,dif_neg off]
      exact normal
  · simp only [rotate,Stack.rotate,rest,root,if_neg ready]
    exact normal

theorem pick_eq {s : Deck} {t n : Nat} (good : Well t s) (clean : Ready [] (banks s))
    (p : Nat → Nat) (more : 0 < n) :
    EqualHop (pick p t n more s) (Stack.pick p t n more (erase s)) := by
  have equal := window_eq t n s
  by_cases sl : 0 < window t n s
  · have gap : 0 < Stack.window t n (erase s) := equal ▸ sl
    simp only [pick,Stack.pick,dif_pos sl,dif_pos gap]
    exact ⟨equal,rfl,good.valid⟩
  · have gap : ¬ 0 < Stack.window t n (erase s) := by rwa [← equal]
    simp only [pick,Stack.pick,dif_neg sl,dif_neg gap]
    cases s with
    | nil => exact one_eq good clean p more
    | cons h rest => exact rotate_eq good clean p more


def skip (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) : Deck :=
  if more : 0 < n then
    let h := pick p t n more s
    skip p (t+h.ticks) h.after (n-h.ticks)
  else s
termination_by n
decreasing_by
  have shrinks (v : Hop n) : n-v.ticks < n := by
    have := v.pos
    have := v.cap
    omega
  exact shrinks _

theorem pick_state {s : Deck} {t n : Nat} {u : IDs} (good : Well t s)
    (prev : Holds u (banks s)) (nd : u.Nodup) (p : Nat → Nat) (more : 0 < n) :
    let h := pick p t n more s
    Well (t+h.ticks) h.after ∧ Holds u (banks h.after) := by
  let h := pick p t n more s
  let z := Stack.pick p t n more (erase s)
  let m := Jump.choose p t n more (banks s)
  have first : EqualHop h z := pick_eq good (no_batch prev nd) p more
  have second : Stack.Agrees z m := Stack.pick_eq good.cache good.order p more
  obtain ⟨len,eq,safe⟩ := first
  obtain ⟨timed,unpacked,cache⟩ := second
  have state : banks h.after = Jump.blankRun p t (banks s) m.ticks := by
    rw [banks,eq,unpacked,m.exactState]
  refine ⟨⟨safe,?_,?_⟩,?_⟩
  · rw [eq]
    exact cache
  · rw [state,len,timed]
    exact Stack.finish_order good.order _ _ _
  · rw [state]
    exact blank_holds prev t p _

theorem skip_eq {s : Deck} {t : Nat} {u : IDs} (good : Well t s)
    (prev : Holds u (banks s)) (nd : u.Nodup) (p : Nat → Nat) (n : Nat) :
    erase (skip p t s n) = Stack.skip p t (erase s) n ∧
    Well (t+n) (skip p t s n) ∧ Holds u (banks (skip p t s n)) := by
  induction n using Nat.strongRecOn generalizing t s with
  | ind n ih =>
    rw [skip,Stack.skip]
    by_cases more : 0 < n
    · rw [dif_pos more,dif_pos more]
      let h := pick p t n more s
      let z := Stack.pick p t n more (erase s)
      have agree : EqualHop h z := pick_eq good (no_batch prev nd) p more
      obtain ⟨length,state,_⟩ := agree
      obtain ⟨valid,ids⟩ := pick_state good prev nd p more
      have fewer : n - h.ticks < n := by
        have := h.pos
        omega
      obtain ⟨eq,order,hold⟩ := ih _ fewer valid ids
      refine ⟨eq.trans ?_,?_,hold⟩
      · change Stack.skip p (t+h.ticks) (erase h.after) (n-h.ticks) = _
        rw [length,state]
      · have same : t+n = t+h.ticks+(n-h.ticks) := by have := h.cap; omega
        rw [same]
        exact order
    · rw [dif_neg more,dif_neg more]
      have zero : n = 0 := by omega
      rw [zero]
      exact ⟨rfl,good,prev⟩

def block (p : Nat → Nat) (t : Nat) (fresh : IDs) (s : Deck) : Nat → Deck
  | 0 => s
  | n+1 => skip p (t+1) (update t p fresh s) n

theorem block_eq {s : Deck} {t : Nat} {u fresh : IDs} (good : Well t s)
    (prev : Holds u (banks s)) (nd : (u ++ fresh).Nodup) (p : Nat → Nat)
    {n : Nat} (pos : 0 < n) :
    erase (block p t fresh s n) = Stack.block p t fresh (erase s) n ∧
    Well (t+n) (block p t fresh s n) ∧ Holds (u ++ fresh) (banks (block p t fresh s n)) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨eq,valid⟩ := update_eq good (ready prev nd) p
    have next : Holds (u ++ fresh) (banks (update t p fresh s)) := by
      rw [banks,eq,Stack.update_eq good.cache good.order]
      exact execute_holds prev _ _ _
    obtain ⟨result,well,holds⟩ := skip_eq valid next nd p n
    rw [block,Stack.block,← eq,show t+n.succ = t+1+n by omega]
    exact ⟨result,well,holds⟩

#print axioms pick_eq
#print axioms skip_eq
#print axioms block_eq
end Ticket.Machine.Leftist

