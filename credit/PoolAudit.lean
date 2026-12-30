import Std

/-!
Independent checks for the geometric, trigger-only pool algorithm.
Times in these finite statements are counted in common ticks. Event numbers
also order simultaneous events. The prose argument treats general real input.
-/
namespace PoolAudit

/-- Only the finite range of levels used by an instance needs to be
represented. The rounding grid may be padded monotonically on both sides. -/
structure Grid where
  tick : Nat → Nat
  mono : ∀ {i j}, i ≤ j → tick i ≤ tick j

structure Plan (g : Grid) where
  slot : Nat
  oldest : Nat
  time : Nat
  exponent : Nat
  weight : Nat
  lower : g.tick exponent ≤ weight
  upper : weight < g.tick (exponent + 1)

variable {g : Grid}

def size (a : Plan g) := g.tick a.exponent
def span (a : Plan g) := g.tick (a.exponent + 1)
def stop (a : Plan g) := a.time + span a
def beginPay (a : Plan g) := a.time + size a
def paidAt (a : Plan g) (t : Nat) := beginPay a ≤ t ∧ t < stop a
def crosses (a : Plan g) (cut : Nat) := a.oldest ≤ cut ∧ cut ≤ a.slot

theorem size_lt_span (a : Plan g) : size a < span a :=
  Nat.lt_of_le_of_lt a.lower a.upper

theorem level_gap {a b : Plan g} (h : a.exponent < b.exponent) :
    span a ≤ size b := g.mono h

theorem level_from_mass {a b : Plan g} (h : size a ≤ b.weight) :
    a.exponent ≤ b.exponent := by
  by_cases q : b.exponent < a.exponent
  · have e : b.weight < span b := b.upper
    have v := level_gap q
    omega
  · omega

/-- The atom stays dormant. It is either in the newly born owner's pool,
in an earlier strictly larger pool, or transferred whole to a newer pool. -/
inductive InPool (a : Plan g) : Plan g → Prop
  | received : InPool a a
  | retained (p : Plan g) (big : a.exponent < p.exponent) : InPool a p
  | moved {p q : Plan g} (prev : InPool a p)
      (up : p.exponent ≤ q.exponent) (later : a.time ≤ q.time) : InPool a q

theorem pool_invariant {a p : Plan g} (h : InPool a p) :
    a.exponent < p.exponent ∨ (a.exponent = p.exponent ∧ a.time ≤ p.time) := by
  induction h with
  | received => exact Or.inr ⟨rfl, Nat.le_refl _⟩
  | retained _ ht => exact Or.inl ht
  | moved _ _ _ ih => omega

/-- Only these two releases are legal. A takeover is never a release. -/
def Trigger (p b : Plan g) : Prop :=
  (stop p ≤ b.time ∧ size p ≤ b.weight) ∨ span p ≤ b.weight

theorem first_release {a p b : Plan g} (route : InPool a p)
    (timeOrder : a.time ≤ b.time) (release : Trigger p b) :
    stop a ≤ beginPay b := by
  have inv := pool_invariant route
  have weak : span a ≤ span p := by
    unfold span
    exact g.mono (by omega)
  have heavy : span a ≤ b.weight → stop a ≤ beginPay b := by
    intro mass
    have upper : b.weight < span b := b.upper
    have bigger : a.exponent < b.exponent := by
      by_cases rev : b.exponent ≤ a.exponent
      · have le : span b ≤ span a := by
          unfold span
          exact g.mono (by omega)
        omega
      · omega
    have gap := level_gap bigger
    unfold stop beginPay
    omega
  rcases release with ⟨deadline, mass⟩ | overload
  · rcases inv with big | same
    · have g := level_gap big
      exact heavy (by omega)
    · unfold stop at deadline
      unfold stop beginPay
      omega
  · exact heavy (by omega)

/-- Further recycling cannot move the first admissible issue time backwards. -/
inductive Reissued (a : Plan g) : Plan g → Prop
  | first {p b : Plan g} (route : InPool a p) (later : a.time ≤ b.time)
      (rel : Trigger p b) : Reissued a b
  | again {b c : Plan g} (prev : Reissued a b) (done : stop b ≤ c.time) :
      Reissued a c

theorem all_releases {a b : Plan g} (r : Reissued a b) : stop a ≤ beginPay b := by
  induction r with
  | first route later rel => exact first_release route later rel
  | @again b _ _ done ih =>
    have diff := size_lt_span b
    unfold stop beginPay at *
    omega

theorem disjoint_at_tick {a b : Plan g} {t : Nat}
    (early : paidAt a t) (late : paidAt b t)
    (history : b.oldest ≤ a.slot → Reissued a b) :
    a.slot < b.oldest := by
  by_cases old : b.oldest ≤ a.slot
  · have h := all_releases (history old)
    unfold paidAt at *
    omega
  · omega

theorem one_at_cut {a b : Plan g} {t cut : Nat}
    (early : paidAt a t) (late : paidAt b t)
    (history : b.oldest ≤ a.slot → Reissued a b)
    (aHit : crosses a cut) (bHit : crosses b cut) : False := by
  have hx := disjoint_at_tick early late history
  unfold crosses at *
  omega

/-- Once an individual record is reissued, a pre-cut plan cannot pay it
after that cut if a second pre-cut plan also contains the record. -/
theorem old_charge_once {a b : Plan g} {cut t : Nat}
    (ripe : stop a ≤ b.time) (ordered : b.time ≤ cut) (after : cut ≤ t) :
    ¬paidAt a t := by
  unfold paidAt
  omega

structure Piece where
  weight : Nat
  due : Nat

def massReady (t : Nat) : List Piece → Nat
  | [] => 0
  | x :: xs => (if x.due ≤ t then x.weight else 0) + massReady t xs

def countReady (t : Nat) : List Piece → Nat
  | [] => 0
  | x :: xs => (if x.due ≤ t then 1 else 0) + countReady t xs

def ordered (xs : List Piece) := xs.Pairwise (fun x y => x.due ≤ y.due)

/-- In the physical list after the longest strict prefix is merged, its first
two components reach the threshold whenever there are at least two. If the
prefix was empty, the very first component already reaches the threshold. -/
def headBound (limit : Nat) : List Piece → Prop
  | a :: b :: _ => limit ≤ a.weight + b.weight
  | _ => True

theorem all_unready {t : Nat} {xs : List Piece}
    (future : ∀ x ∈ xs, t < x.due) : countReady t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have p := List.forall_mem_cons.mp future
    have h : ¬ a.due ≤ t := by omega
    simp only [countReady, if_neg h, ih p.2, Nat.zero_add]

theorem one_ready {xs : List Piece} {limit t : Nat}
    (sort : ordered xs) (head : headBound limit xs)
    (stable : massReady t xs < limit) :
    countReady t xs ≤ 1 := by
  cases xs with
  | nil => simp [countReady]
  | cons a xs =>
    cases xs with
    | nil => simp [countReady]; split <;> omega
    | cons b bs =>
      have pairs := List.pairwise_cons.mp sort
      have ab := pairs.1 b (by simp)
      have bound : limit ≤ a.weight + b.weight := head
      have later : t < b.due := by
        by_cases h : b.due ≤ t
        · have left : a.due ≤ t := Nat.le_trans ab h
          simp only [massReady, if_pos left, if_pos h] at stable
          omega
        · omega
      have tail := (List.pairwise_cons.mp pairs.2).1
      have zero : countReady t (b :: bs) = 0 := by
        apply all_unready
        exact List.forall_mem_cons.mpr ⟨later, fun x hx => Nat.lt_of_lt_of_le later (tail x hx)⟩
      rw [countReady, zero]
      split <;> omega

/-- If a physical component is kept beyond its constituent deadlines, it
remains unpaid until the last constituent matures. In any stable pool, each
nonready component therefore provides a different unripe raw atom. -/
theorem stable_read {xs : List Piece} {limit t atoms : Nat}
    (sort : ordered xs) (head : headBound limit xs)
    (stable : massReady t xs < limit)
    (witnesses : xs.length - countReady t xs ≤ atoms)
    (ownerUnripe : 1 ≤ atoms) : xs.length ≤ 2 * atoms := by
  have h := one_ready sort head stable
  omega

/-- Building one new atom and at most one prefix, then charging two
reader slots for at most its own lifespan. -/
def charge (a : Plan g) := a.weight + 3 * span a

theorem charge_dyadic (a : Plan g) (grid : span a = 2 * size a) :
    charge a ≤ 7 * a.weight ∧ charge a ≤ 8 * (span a - size a) := by
  have h : size a ≤ a.weight := a.lower
  have u : a.weight < span a := a.upper
  unfold charge
  omega

theorem charge_seven_thirds (a : Plan g) (grid : 3 * span a = 7 * size a) :
    charge a ≤ 8 * a.weight ∧ charge a ≤ 7 * (span a - size a) := by
  have h : size a ≤ a.weight := a.lower
  have u : a.weight < span a := a.upper
  unfold charge
  omega

theorem charge_thirteen_sixths (a : Plan g) (grid : 6 * span a = 13 * size a) :
    2 * charge a ≤ 15 * a.weight ∧ 2 * charge a ≤ 15 * (span a - size a) := by
  have h : size a ≤ a.weight := a.lower
  have u : a.weight < span a := a.upper
  unfold charge
  omega

theorem full_bound_dyadic {initial build reads zeros prior after tail alg : Nat}
    (birth : initial ≤ build) (freeZeros : zeros ≤ reads)
    (firstClass : prior ≤ 7 * (build - initial))
    (secondClass : after ≤ 8 * reads)
    (terminal : tail ≤ 7 * initial)
    (fees : alg ≤ prior + after + tail + zeros) :
    alg ≤ 7 * build + 9 * reads ∧ alg ≤ 9 * (build + reads) := by
  omega

theorem full_bound_seven_thirds {initial build reads zeros prior after tail alg : Nat}
    (birth : initial ≤ build) (freeZeros : zeros ≤ reads)
    (firstClass : prior ≤ 8 * (build - initial))
    (secondClass : after ≤ 7 * reads)
    (terminal : tail ≤ 8 * initial)
    (fees : alg ≤ prior + after + tail + zeros) :
    alg ≤ 8 * (build + reads) := by
  omega

#print axioms PoolAudit.first_release
#print axioms PoolAudit.all_releases
#print axioms PoolAudit.one_at_cut
#print axioms PoolAudit.old_charge_once
#print axioms PoolAudit.one_ready
#print axioms PoolAudit.stable_read
#print axioms PoolAudit.charge_dyadic
#print axioms PoolAudit.charge_seven_thirds
#print axioms PoolAudit.charge_thirteen_sixths
#print axioms PoolAudit.full_bound_dyadic
#print axioms PoolAudit.full_bound_seven_thirds
end PoolAudit
