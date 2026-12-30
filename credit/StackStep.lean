import StackCache

namespace Ticket.Machine.Stack
open Scale Jump

def extend (a : Harvest) (bs : List Bank) : Harvest := {a with idle := a.idle ++ bs}

theorem empty_prefix {t : Nat} {rest : List Bank} (q : Quiet (t+1) rest) (fresh : IDs) :
    takeAll t fresh rest = ⟨fresh,0,[],0,t,[],rest⟩ := by
  induction rest with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨sl,quiet⟩ := quiet_cons.mp q
    rw [takeAll,sleeps_wake sl,ih quiet]
    simp [Harvest.plus]

theorem take_suffix {t : Nat} {rest : List Bank} (q : Quiet (t+1) rest)
    (fresh : IDs) (front : List Bank) :
    takeAll t fresh (front ++ rest) = extend (takeAll t fresh front) rest := by
  induction front with
  | nil => exact empty_prefix q fresh
  | cons b bs ih =>
    rw [List.cons_append,takeAll,takeAll,ih]
    simp [Harvest.plus,extend,List.append_assoc]

theorem suffix_out {t : Nat} {p : Nat → Nat} {a : Harvest} {rest : List Bank}
    (high : ∀ b ∈ rest, gate a p t < b.root.due) :
    (extend a rest).output p t = a.output p t ++ rest := by
  let r := a.root p t
  change assemble r a.pool (a.idle ++ rest) = assemble r a.pool a.idle ++ rest
  by_cases zero : r.mass = 0
  · simp only [assemble,if_pos zero]
    split <;> rfl
  · have pos : a.limit p ≠ 0 := zero
    have empty : takeIn r.due rest = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have late := high b hb
      rw [gate,if_neg pos] at late
      exact fun h => Nat.not_le_of_gt late (of_decide_eq_true h)
    have stay := (leave_all (List.length_eq_zero_iff.mpr empty)).1
    have first : takeIn r.due (a.idle ++ rest) = takeIn r.due a.idle := by
      unfold takeIn at *
      rw [List.filter_append,empty,List.append_nil]
    have last : leave r.due (a.idle ++ rest) = leave r.due a.idle ++ rest := by
      unfold leave at *
      rw [List.filter_append,stay]
    simp only [assemble,if_neg zero,first,last,List.cons_append]

structure Slice where
  h : Harvest
  kept : Deck
  popped : Nat
deriving Repr

/-- No scan of the retained suffix. The first pass stops at a cached
minimum. The second pass checks only the next pool's root time. -/
def split (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) : Slice :=
  let w := wakePrefix t s
  let a := takeAll t fresh w.1
  let u := adoptPrefix (gate a p t) w.2
  ⟨extend a u.1,u.2,w.1.length+u.1.length⟩

def update (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) : Deck :=
  let z := split t p fresh s
  prepend (z.h.output p t) z.kept

structure SplitOK (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) (z : Slice) : Prop where
  valid : Cached z.kept
  full : takeAll t fresh (unpack s) = extend z.h (unpack z.kept)
  low : ∀ b ∈ z.h.idle, b.root.due ≤ gate z.h p t
  high : ∀ b ∈ unpack z.kept, gate z.h p t < b.root.due
  count : z.popped + (unpack z.kept).length = (unpack s).length
  tail : (unpack s).drop z.popped = unpack z.kept

theorem split_ok {t : Nat} {s : Deck} (cache : Cached s) (order : Ordered t (unpack s))
    (p : Nat → Nat) (fresh : IDs) : SplitOK t p fresh s (split t p fresh s) := by
  let w := wakePrefix t s
  let a := takeAll t fresh w.1
  let d := gate a p t
  let u := adoptPrefix d w.2
  obtain ⟨part,remaining,quiet⟩ := wake_spec t cache
  have shape := order.sorted
  rw [part] at shape
  have tail := (List.pairwise_append.mp shape).2.1
  obtain ⟨cut,valid,low,high⟩ := adopt_spec d remaining tail
  have initial : takeAll t fresh (unpack s) = extend a (unpack w.2) := by
    rw [part,take_suffix quiet]
  have eq : gate (takeAll t fresh (unpack s)) p t = d := by rw [initial]; rfl
  have through := (gate_covers order fresh p).2
  rw [eq] at through
  have before := wake_before cache order.sorted through
  have total : unpack s = w.1 ++ u.1 ++ unpack u.2 := by
    rw [List.append_assoc,part]
    exact congrArg (List.append w.1) cut
  refine ⟨valid,?_,?_,high,?_,?_⟩
  · rw [initial]
    change extend a (unpack (wakePrefix t s).2) = extend (extend a u.1) (unpack u.2)
    rw [cut]
    simp [extend,List.append_assoc,u,w]
  · intro b hb
    change b ∈ a.idle ++ u.1 at hb
    rcases List.mem_append.mp hb with root|adopt
    · exact before b ((idle_info t fresh w.1).1.subset root)
    · exact low b adopt
  · change w.1.length + u.1.length + (unpack u.2).length = (unpack s).length
    rw [total,List.length_append,List.length_append]
  · change (unpack s).drop (w.1.length + u.1.length) = unpack u.2
    rw [total,← List.length_append,List.drop_left]

theorem update_eq {s : Deck} {t : Nat} (cache : Cached s)
    (order : Ordered t (unpack s)) (p : Nat → Nat) (fresh : IDs) :
    unpack (update t p fresh s) = execute t p fresh (unpack s) := by
  have ok := split_ok cache order p fresh
  rw [update,unpack_prepend,execute,ok.full,suffix_out ok.high]

theorem update_ok {s : Deck} {t : Nat} (cache : Cached s)
    (order : Ordered t (unpack s)) (p : Nat → Nat) (fresh : IDs) :
    Cached (update t p fresh s) ∧ Ordered (t+1) (unpack (update t p fresh s)) := by
  refine ⟨prepend_ok _ (split_ok cache order p fresh).valid,?_⟩
  rw [update_eq cache order]
  exact execute_order order _ _


theorem consume_idle {a : Harvest} {rest : List Bank} {t : Nat} {p : Nat → Nat}
    (quiet : Quiet (t+1) a.idle) (low : ∀ b ∈ a.idle, b.root.due ≤ gate a p t)
    (high : ∀ b ∈ rest, gate a p t < b.root.due) :
    adoptions (a.root p t) (a.idle ++ rest) = a.idle.length ∧
      (a.output p t).length ≤ 1 := by
  by_cases free : a.limit p = 0
  · have empty : a.idle = [] := by
      cases h : a.idle with
      | nil => rfl
      | cons b tail =>
        have hb : b ∈ a.idle := by rw [h]; exact List.mem_cons_self
        have late := (quiet b hb).1
        have early := low b hb
        rw [gate,if_pos free] at early
        omega
    have root : (a.root p t).mass = 0 := free
    simp only [adoptions,root,if_true,empty,Harvest.output,assemble]
    split <;> simp
  · have below : takeIn (a.root p t).due a.idle = a.idle := by
      apply List.filter_eq_self.mpr
      intro b hb
      have catchUp := low b hb
      rw [gate,if_neg free] at catchUp
      exact decide_eq_true catchUp
    have none : takeIn (a.root p t).due rest = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have late := high b hb
      rw [gate,if_neg free] at late
      exact fun h => Nat.not_le_of_gt late (of_decide_eq_true h)
    have left : leave (a.root p t).due a.idle = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have caught := (List.filter_eq_self.mp below) b hb
      simp [caught]
    have eq : takeIn (a.root p t).due (a.idle ++ rest) = a.idle := by
      unfold takeIn at *
      rw [List.filter_append,below,none,List.append_nil]
    have mass : (a.root p t).mass ≠ 0 := free
    simp [adoptions,eq,Harvest.output,assemble,mass,left]

theorem pop_count {t : Nat} {s : Deck} (cache : Cached s)
    (order : Ordered t (unpack s)) (p : Nat → Nat) (fresh : IDs) :
    let z := split t p fresh s
    let a := takeAll t fresh (unpack s)
    z.popped = total (awaken t) (unpack s) + adoptions (a.root p t) a.idle ∧
      (z.h.output p t).length ≤ 1 := by
  let z := split t p fresh s
  have ok := split_ok cache order p fresh
  obtain ⟨_,quiet,amount⟩ := idle_info t fresh (unpack s)
  rw [ok.full] at quiet amount
  have sl : Quiet (t+1) z.h.idle :=
    fun b hb => quiet b (List.mem_append_left _ hb)
  obtain ⟨size,limit⟩ := consume_idle sl ok.low ok.high
  refine ⟨?_,limit⟩
  dsimp only
  rw [ok.full]
  change z.popped = total (awaken t) (unpack s) +
      adoptions (z.h.root p t) (z.h.idle ++ unpack z.kept)
  rw [size]
  have count : z.popped + (unpack z.kept).length = (unpack s).length := ok.count
  change (z.h.idle ++ unpack z.kept).length + total (awaken t) (unpack s) =
    (unpack s).length at amount
  rw [List.length_append] at amount
  omega

theorem wake_minimal {t : Nat} {s : Deck} (ok : Cached s) (n : Nat)
    (asleep : Quiet (t+1) ((unpack s).drop n)) : (wakePrefix t s).1.length ≤ n := by
  induction s generalizing n with
  | nil => simp [wakePrefix]
  | cons h s ih =>
    rw [Cached] at ok
    by_cases sl : t < h.first
    · simp [wakePrefix,sl]
    · cases n with
      | zero =>
        rw [List.drop_zero] at asleep
        exact False.elim (sl ((ok.1 _).mpr asleep))
      | succ n =>
        rw [wakePrefix,if_neg sl]
        exact Nat.succ_le_succ (ih ok.2 n asleep)

#print axioms pop_count
#print axioms wake_minimal
#print axioms split_ok
#print axioms update_eq
#print axioms update_ok
end Ticket.Machine.Stack

