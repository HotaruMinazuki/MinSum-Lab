import StackOrder

/-! A stack node stores one bank and the earliest wake time in its
entire suffix. Suffix metadata is untouched by front pushes and pops. -/
namespace Ticket.Machine.Stack
open Scale Jump

structure Entry where
  pool : Bank
  first : Nat
deriving Repr, DecidableEq

abbrev Deck := List Entry
def unpack (s : Deck) := s.map Entry.pool

def Cached : Deck → Prop
  | [] => True
  | h::s => (∀ u, u ≤ h.first ↔ Quiet u (unpack (h::s))) ∧ Cached s

def wakeTime (b : Bank) := earliest b.root.due b.rest

def push (b : Bank) (s : Deck) : Deck :=
  let w := match s with
    | [] => wakeTime b
    | h::_ => min (wakeTime b) h.first
  ⟨b,w⟩::s

def prepend : List Bank → Deck → Deck
  | [], s => s
  | b::bs,s => push b (prepend bs s)

def fromList (bs : List Bank) := prepend bs []

theorem unpack_push (b : Bank) (s : Deck) : unpack (push b s) = b::unpack s := rfl

theorem wakeTime_eq (b : Bank) (u : Nat) :
    u ≤ wakeTime b ↔ u ≤ b.root.due ∧ ∀ f ∈ b.rest, u ≤ f.due := by
  constructor
  · intro low
    exact ⟨Nat.le_trans low (earliest_le _ _),
      fun f hf => Nat.le_trans low (earliest_due _ hf)⟩
  · rintro ⟨due,rest⟩
    exact earliest_after due rest

theorem push_ok (b : Bank) {s : Deck} (ok : Cached s) : Cached (push b s) := by
  simp only [push,Cached]
  refine ⟨?_,ok⟩
  intro u
  change (_ ↔ Quiet u (b::unpack s))
  unfold Quiet
  rw [List.forall_mem_cons,← wakeTime_eq]
  cases s with
  | nil => simp [unpack]
  | cons h s =>
    rw [Cached] at ok
    change u ≤ min (wakeTime b) h.first ↔ u ≤ wakeTime b ∧ Quiet u (unpack (h::s))
    rw [← ok.1]
    omega

theorem prepend_ok (bs : List Bank) {s : Deck} (ok : Cached s) : Cached (prepend bs s) := by
  induction bs with
  | nil => exact ok
  | cons b bs ih => exact push_ok b ih

theorem unpack_prepend (bs : List Bank) (s : Deck) : unpack (prepend bs s) = bs ++ unpack s := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [prepend,unpack_push,ih,List.cons_append]

theorem fromList_ok (bs : List Bank) : Cached (fromList bs) :=
  prepend_ok bs (show Cached [] from True.intro)

theorem unpack_list (bs : List Bank) : unpack (fromList bs) = bs := by
  rw [fromList,unpack_prepend]
  simp [unpack]

/-- Drop through the last woken pool, using the cached suffix minimum. -/
def wakePrefix (t : Nat) : Deck → List Bank × Deck
  | [] => ([],[])
  | h::rest =>
    if t < h.first then ([],h::rest) else
      let next := wakePrefix t rest
      (h.pool::next.1,next.2)

/-- Then take the remaining sleeping pools with small enough root times. -/
def adoptPrefix (d : Nat) : Deck → List Bank × Deck
  | [] => ([],[])
  | h::rest =>
    if h.pool.root.due ≤ d then
      let next := adoptPrefix d rest
      (h.pool::next.1,next.2)
    else ([],h::rest)

theorem wake_spec (t : Nat) {s : Deck} (ok : Cached s) :
    let z := wakePrefix t s
    unpack s = z.1 ++ unpack z.2 ∧ Cached z.2 ∧ Quiet (t+1) (unpack z.2) := by
  induction s with
  | nil => exact ⟨rfl,True.intro,by intro b hb; contradiction⟩
  | cons h s ih =>
    have whole := ok
    rw [Cached] at ok
    by_cases no : t < h.first
    · simp only [wakePrefix,if_pos no]
      exact ⟨rfl,whole,(ok.1 _).mp no⟩
    · obtain ⟨split,valid,rest⟩ := ih ok.2
      simp only [wakePrefix,if_neg no]
      exact ⟨congrArg (List.cons h.pool) split,valid,rest⟩

theorem wake_before {s : Deck} {t d : Nat} (ok : Cached s)
    (sorted : (unpack s).Pairwise Earlier)
    (through : ∀ b ∈ unpack s, ¬ Sleeps t b → b.root.due ≤ d) :
    ∀ b ∈ (wakePrefix t s).1, b.root.due ≤ d := by
  induction s with
  | nil => simp [wakePrefix]
  | cons h s ih =>
    have chain := List.pairwise_cons.mp sorted
    rw [Cached] at ok
    by_cases no : t < h.first
    · simp [wakePrefix,no]
    · have due : h.pool.root.due ≤ d := by
        apply Nat.le_of_not_gt
        intro late
        apply no
        apply (ok.1 (t+1)).mpr
        intro b hb
        have lower : h.pool.root.due ≤ b.root.due := by
          rcases List.mem_cons.mp hb with rfl|mem
          · exact Nat.le_refl _
          · exact (chain.1 _ mem).1
        by_cases sl : Sleeps t b
        · exact sl
        · have := through b hb sl
          omega
      rw [wakePrefix,if_neg no]
      exact List.forall_mem_cons.mpr ⟨due,ih ok.2 chain.2
        (fun b hb => through b (List.mem_cons_of_mem _ hb))⟩

theorem adopt_spec (d : Nat) {s : Deck} (ok : Cached s)
    (sorted : (unpack s).Pairwise Earlier) :
    let z := adoptPrefix d s
    unpack s = z.1 ++ unpack z.2 ∧ Cached z.2 ∧
      (∀ b ∈ z.1, b.root.due ≤ d) ∧ (∀ b ∈ unpack z.2, d < b.root.due) := by
  induction s with
  | nil => exact ⟨rfl,True.intro,by simp [adoptPrefix],by simp [adoptPrefix,unpack]⟩
  | cons h s ih =>
    have whole := ok
    rw [Cached] at ok
    have order := List.pairwise_cons.mp sorted
    by_cases due : h.pool.root.due ≤ d
    · obtain ⟨split,valid,before,after⟩ := ih ok.2 order.2
      simp only [adoptPrefix,if_pos due]
      exact ⟨congrArg (List.cons h.pool) split,valid,List.forall_mem_cons.mpr ⟨due,before⟩,after⟩
    · simp only [adoptPrefix,if_neg due]
      refine ⟨rfl,whole,by simp,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact Nat.lt_of_not_ge due
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge due) (order.1 b mem).1

#print axioms wake_spec
#print axioms wake_before
#print axioms adopt_spec
end Ticket.Machine.Stack

