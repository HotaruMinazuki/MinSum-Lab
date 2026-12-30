import StackStep

/-! Replace both minimum scans in the jump controller with the cached
head minimum. Normal events use the prefix-only stack update. -/
namespace Ticket.Machine.Stack
open Scale Jump

def window (t n : Nat) : Deck → Nat
  | [] => n
  | h::_ => min (t+n) h.first - t

theorem window_le (t n : Nat) (s : Deck) : window t n s ≤ n := by
  cases s <;> rw [window] <;> omega

theorem window_eq {s : Deck} (ok : Cached s) (t n : Nat) :
    window t n s = span t n (unpack s) := by
  cases s with
  | nil =>
    change n = (t+n)-t
    omega
  | cons h s =>
    rw [Cached] at ok
    apply Nat.le_antisymm
    · by_cases pos : 0 < window t n (h::s)
      · apply span_at_least (window_le _ _ _)
        apply (ok.1 _).mp
        rw [window] at *
        omega
      · omega
    · have cap := span_le t n (unpack (h::s))
      by_cases pos : 0 < span t n (unpack (h::s))
      · have low := (ok.1 _).mpr (span_quiet pos)
        rw [window]
        omega
      · omega

def zeroDeck (t : Nat) (xs : IDs) (rest : Deck) :=
  if xs = [] then rest else push (single xs 0 t) rest

theorem zero_eq (t : Nat) (xs : IDs) (rest : Deck) :
    unpack (zeroDeck t xs rest) = archive t xs (unpack rest) := by
  rw [zeroDeck,archive]
  split <;> rfl

theorem zero_ok (t : Nat) (xs : IDs) {rest : Deck} (ok : Cached rest) :
    Cached (zeroDeck t xs rest) := by
  rw [zeroDeck]
  split
  · exact ok
  · exact push_ok _ ok

structure Hop (n : Nat) where
  ticks : Nat
  after : Deck
  pos : 0 < ticks
  cap : ticks ≤ n

def one (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) (more : 0 < n) : Hop n :=
  ⟨1,update t p [] s,Nat.zero_lt_one,more⟩

def rotate (p : Nat → Nat) (t : Nat) (h : Entry) (s : Deck)
    (n : Nat) (more : 0 < n) : Hop n :=
  if h.pool.root.due ≤ t ∧ h.pool.rest = [] then
    let d := window t n s
    if alone : 0 < d then
      let w := total p h.pool.main.xs
      if zero : w = 0 then
        ⟨d,zeroDeck (t+d) h.pool.main.xs s,alone,window_le _ _ _⟩
      else
        let k := (d-1)/w
        if many : 0 < k then
          have enough : k*w ≤ d-1 := Nat.div_mul_le_self _ _
          ⟨k*w,push (single h.pool.main.xs w (t+k*w)) s,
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

def Agrees {n t : Nat} {p : Nat → Nat} {s : Deck}
    (x : Hop n) (m : Move p t (unpack s) n) :=
  x.ticks = m.ticks ∧ unpack x.after = m.after ∧ Cached x.after

theorem one_eq {t n : Nat} {s : Deck} (ok : Cached s) (ord : Ordered t (unpack s))
    (p : Nat → Nat) (more : 0 < n) :
    Agrees (one p t s n more) (once p t (unpack s) n more) :=
  ⟨rfl,update_eq ok ord p [],(update_ok ok ord p []).1⟩

theorem rotate_eq {t n : Nat} {h : Entry} {s : Deck}
    (ok : Cached (h::s)) (ord : Ordered t (unpack (h::s)))
    (p : Nat → Nat) (more : 0 < n) :
    Agrees (s:=h::s) (rotate p t h s n more)
      (turn p t h.pool (unpack s) n more) := by
  have whole := ok
  rw [Cached] at ok
  have normal := one_eq whole ord p more
  have d := window_eq ok.2 t n
  by_cases ready : h.pool.root.due ≤ t ∧ h.pool.rest = []
  · by_cases alone : 0 < window t n s
    · have active : 0 < span t n (unpack s) := d ▸ alone
      by_cases zero : total p h.pool.main.xs = 0
      · simp only [rotate,turn,if_pos ready,dif_pos ready,dif_pos alone,dif_pos active,
          dif_pos zero,Agrees,zero_eq]
        rw [d]
        exact ⟨rfl,rfl,zero_ok _ _ ok.2⟩
      · by_cases many : 0 < (window t n s - 1) / total p h.pool.main.xs
        · have large : 0 < (span t n (unpack s)-1)/total p h.pool.main.xs := by
            rwa [← d]
          simp only [rotate,turn,if_pos ready,dif_pos ready,dif_pos alone,dif_pos active,
            dif_neg zero,dif_pos many,dif_pos large,Agrees,unpack_push]
          rw [d]
          exact ⟨rfl,rfl,push_ok _ ok.2⟩
        · have small : ¬ 0 < (span t n (unpack s)-1)/total p h.pool.main.xs := by
            rwa [← d]
          simp only [rotate,turn,if_pos ready,dif_pos ready,dif_pos alone,dif_pos active,
            dif_neg zero,dif_neg many,dif_neg small]
          exact normal
    · have off : ¬ 0 < span t n (unpack s) := by rwa [← d]
      simp only [rotate,turn,if_pos ready,dif_pos ready,dif_neg alone,dif_neg off]
      exact normal
  · simp only [rotate,turn,if_neg ready,dif_neg ready]
    exact normal

theorem pick_eq {t n : Nat} {s : Deck}
    (ok : Cached s) (ord : Ordered t (unpack s)) (p : Nat → Nat) (more : 0 < n) :
    Agrees (pick p t n more s) (choose p t n more (unpack s)) := by
  have equal := window_eq ok t n
  by_cases sl : 0 < window t n s
  · have gap : 0 < span t n (unpack s) := equal ▸ sl
    simp only [pick,choose,dif_pos sl,dif_pos gap]
    exact ⟨equal,rfl,ok⟩
  · have gap : ¬ 0 < span t n (unpack s) := by rwa [← equal]
    simp only [pick,choose,dif_neg sl,dif_neg gap]
    cases s with
    | nil => exact one_eq ok ord p more
    | cons h rest => exact rotate_eq ok ord p more


theorem hop_short {n : Nat} (h : Hop n) : n-h.ticks < n := by
  have := h.pos
  have := h.cap
  omega

def skip (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) : Deck :=
  if more : 0 < n then
    let h := pick p t n more s
    skip p (t+h.ticks) h.after (n-h.ticks)
  else s
termination_by n
decreasing_by exact hop_short _

theorem skip_eq {t : Nat} {s : Deck} (ok : Cached s)
    (ord : Ordered t (unpack s)) (p : Nat → Nat) (n : Nat) :
    unpack (skip p t s n) = Jump.fast p t (unpack s) n ∧ Cached (skip p t s n) := by
  induction n using Nat.strongRecOn generalizing t s with
  | ind n ih =>
    rw [skip,Jump.fast]
    by_cases more : 0 < n
    · rw [dif_pos more,dif_pos more]
      let h := pick p t n more s
      let m := choose p t n more (unpack s)
      have good : Agrees h m := pick_eq ok ord p more
      obtain ⟨length,next,valid⟩ := good
      have ordered : Ordered (t+h.ticks) (unpack h.after) := by
        rw [length,next,← m.exactState]
        exact finish_order ord _ _ _
      have move := ih (n-h.ticks) (hop_short h) valid ordered
      refine ⟨move.1.trans ?_,move.2⟩
      rw [next,length]
    · rw [dif_neg more,dif_neg more]
      exact ⟨rfl,ok⟩

def block (p : Nat → Nat) (t : Nat) (fresh : IDs) (s : Deck) : Nat → Deck
  | 0 => s
  | n+1 => skip p (t+1) (update t p fresh s) n

theorem block_eq {t : Nat} {s : Deck} (ok : Cached s) (ord : Ordered t (unpack s))
    (p : Nat → Nat) (fresh : IDs) (n : Nat) :
    unpack (block p t fresh s n) = Jump.segment p t fresh (unpack s) n ∧
      Cached (block p t fresh s n) := by
  cases n with
  | zero => exact ⟨rfl,ok⟩
  | succ n =>
    obtain ⟨a,b⟩ := update_ok ok ord p fresh
    obtain ⟨eq,valid⟩ := skip_eq a b p n
    rw [update_eq ok ord] at eq
    exact ⟨eq,valid⟩

#print axioms skip_eq
#print axioms block_eq
#print axioms pick_eq
end Ticket.Machine.Stack

