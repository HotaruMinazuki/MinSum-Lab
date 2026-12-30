import Std

/-!
Tail transfer for fixed additive prices measured in integer units.
Lists of run weights are sorted from heaviest to lightest.
The newly merged root may have price zero, meaning an omitted empty root.
-/
namespace LightestFirst

def tail : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: xs => x + tail 0 xs
  | k+1, _ :: xs => tail k xs

def put (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs => if x ≤ v then v :: x :: xs else x :: put v xs

abbrev Sorted (xs : List Nat) := xs.Pairwise (fun x y => y ≤ x)

theorem put_mem {x v : Nat} {xs : List Nat} :
    x ∈ put v xs ↔ x = v ∨ x ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons a xs ih =>
    rw [put]
    split
    · simp
    · simp [ih, or_left_comm]

theorem sorted_put (v : Nat) {xs : List Nat} (ordered : Sorted xs) :
    Sorted (put v xs) := by
  induction xs with
  | nil => simp [put,Sorted]
  | cons a xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp ordered
    rw [put]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ordered⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := h1 x h
        omega
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih h2⟩
      intro x hx
      rcases put_mem.mp hx with h | h
      · omega
      · exact h1 x h

theorem put_mass (v : Nat) (xs : List Nat) :
    tail 0 (put v xs) = tail 0 xs + v := by
  induction xs with
  | nil => simp [put,tail]
  | cons x xs ih =>
    rw [put]
    split <;> simp only [tail] <;> omega

theorem tail_short (k : Nat) (xs : List Nat) (short : xs.length ≤ k) :
    tail k xs = 0 := by
  induction xs generalizing k with
  | nil => simp [tail]
  | cons x xs ih =>
    simp only [List.length_cons] at short
    cases k with
    | zero => omega
    | succ k => exact ih k (by omega)

theorem tail_append (k : Nat) (xs ys : List Nat) (enough : k ≤ xs.length) :
    tail k (xs ++ ys) = tail k xs + tail 0 ys := by
  induction xs generalizing k with
  | nil =>
    have : k = 0 := by simpa using enough
    simp [this,tail]
  | cons x xs ih =>
    simp only [List.length_cons] at enough
    cases k with
    | zero =>
      have h := ih 0 (by omega)
      simp only [List.cons_append,tail]
      omega
    | succ k => exact ih k (by omega)

theorem gap (k cap : Nat) (xs : List Nat) (heavy : ∀ x ∈ xs, x ≤ cap) :
    tail k xs ≤ tail (k+1) xs + cap := by
  induction xs generalizing k with
  | nil => simp [tail]
  | cons x xs ih =>
    cases k with
    | zero =>
      have := heavy x (by simp)
      simp only [tail]
      omega
    | succ k =>
      exact ih k (by intro a ha; exact heavy _ (by simp [ha]))

/-- Exact cost of the remaining tail when one root of price v is inserted. -/
theorem put_tail (k v : Nat) (xs : List Nat) (ordered : Sorted xs) :
    tail (k+1) (put v xs) = min (tail (k+1) xs + v) (tail k xs) := by
  induction xs generalizing k with
  | nil => simp [put,tail]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    rw [put]
    split
    · have b := gap k v (x :: xs) (by
        intro a ha
        rcases List.mem_cons.mp ha with h | h
        · omega
        · have := first a h
          omega)
      rw [tail]
      omega
    · cases k with
      | zero =>
        simp only [tail]
        rw [put_mass]
        omega
      | succ k => exact ih k rest

/-- A retained row pays the unspent part of the reference budget. -/
theorem slack (k W u : Nat) (xs : List Nat)
    (enough : k < xs.length) (maximal : ∀ x ∈ xs, W ≤ x+u) :
    tail (k+1) xs + W ≤ tail k xs + u := by
  induction xs generalizing k with
  | nil => simp at enough
  | cons x xs ih =>
    simp only [List.length_cons] at enough
    cases k with
    | zero =>
      have := maximal x (by simp)
      simp only [tail]
      omega
    | succ k => exact ih k (by omega) (by intro a ha; exact maximal a (by simp [ha]))

/-- Dominating reference tail values before and after one reference event. -/
def Tracks (r : Nat) (A : List Nat) (B : Nat → Nat) :=
  ∀ k, tail (r*k) A ≤ B k

structure Change (B C : Nat → Nat) (q W : Nat) : Prop where
  mass : B 0 + q = C 0
  lower : ∀ k, min (B (k+1)+q) (B k-W) ≤ C (k+1)

theorem step_budget {kept taken : List Nat} {B C : Nat → Nat} {q W : Nat}
    (ordered : Sorted kept) (old : Tracks 2 (kept ++ taken) B)
    (change : Change B C q W)
    (maximal : ∀ x ∈ kept, W ≤ x+tail 0 taken) :
    Tracks 2 (put (q+tail 0 taken) kept) C := by
  intro k
  cases k with
  | zero =>
    have h := old 0
    simp only [Nat.mul_zero, tail_append 0 kept taken (Nat.zero_le _)] at h
    rw [Nat.mul_zero,put_mass,← change.mass]
    omega
  | succ k =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, put_tail _ _ _ ordered]
    by_cases short : kept.length ≤ 2*k+1
    · rw [tail_short _ _ short]
      omega
    have h1 := old (k+1)
    have h2 := old k
    rw [show 2*(k+1) = 2*k+1+1 by omega, tail_append _ _ _ (by omega)] at h1
    rw [tail_append _ _ _ (by omega)] at h2
    have h3 := slack (2*k) W (tail 0 taken) kept (by omega) maximal
    have h4 := change.lower k
    omega

theorem step_count {kept taken : List Nat} {B C : Nat → Nat} {q W : Nat}
    (ordered : Sorted kept) (old : Tracks 1 (kept ++ taken) B)
    (change : Change B C q W)
    (stop : W ≤ tail 0 taken ∨ ∀ x ∈ kept, W+q ≤ x) :
    Tracks 1 (put (q+tail 0 taken) kept) C := by
  intro k
  cases k with
  | zero =>
    have h := old 0
    simp only [Nat.mul_zero, tail_append 0 kept taken (Nat.zero_le _)] at h
    rw [Nat.mul_zero,put_mass,← change.mass]
    omega
  | succ k =>
    rw [Nat.one_mul, put_tail _ _ _ ordered]
    by_cases short : kept.length ≤ k
    · rw [tail_short _ _ short]
      omega
    have h1 := old (k+1)
    have h2 := old k
    rw [Nat.one_mul, tail_append _ _ _ (by omega)] at h1
    rw [Nat.one_mul, tail_append _ _ _ (by omega)] at h2
    have h4 := change.lower k
    rcases stop with h | h
    · omega
    · have h3 := slack k (W+q) 0 kept (by omega) (by simpa using h)
      omega

/-- Strict positivity, which can be realized by a secondary item-count unit,
turns vanishing tails into the claimed component-count bound. -/
theorem positive_length (k : Nat) (xs : List Nat)
    (pos : ∀ x ∈ xs, 0 < x) (emptyTail : tail k xs = 0) :
    xs.length ≤ k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [tail] at emptyTail
      have := pos x (by simp)
      omega
    | succ k =>
      have h := ih k (by intro a ha; exact pos _ (by simp [ha])) emptyTail
      simp only [List.length_cons]
      omega

theorem read_count {r k : Nat} {B : Nat → Nat} {xs : List Nat}
    (track : Tracks r xs B) (pos : ∀ x ∈ xs, 0 < x) (cover : B k = 0) :
    xs.length ≤ r*k := by
  have := track k
  exact positive_length _ _ pos (by omega)

theorem budget_cost (q W spent actual : Nat) (cap : spent ≤ W)
    (paid : actual ≤ q+spent) : actual ≤ q+W := by omega

theorem count_cost (q W previous last actual : Nat)
    (first_hit : previous < W) (small : last ≤ W+q)
    (paid : actual ≤ q+previous+last) : actual ≤ 2*(q+W) := by omega

/- An independent inequality for arbitrary overlapping reference components.
If a choice includes a newly created set, old uncovered mass plus the batch
is at most new uncovered mass plus the invoice of ALL new sets. -/
variable {X : Type}

def sigma (f : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => f x + sigma f xs

theorem incidence_sum (records : List X) (old fresh after billed : X → Nat)
    (point : ∀ x ∈ records, old x + fresh x ≤ after x + billed x) :
    sigma old records + sigma fresh records ≤ sigma after records + sigma billed records := by
  induction records with
  | nil => simp [sigma]
  | cons x xs ih =>
    have hx := point x (by simp)
    have hs := ih (by intro z hz; exact point z (by simp [hz]))
    simp only [sigma]
    omega

theorem cover_bound (B C : Nat → Nat) (k q W : Nat)
    (split : B (k+1)+q ≤ C (k+1) ∨ B k+q ≤ C (k+1)+(q+W)) :
    min (B (k+1)+q) (B k-W) ≤ C (k+1) := by omega

theorem transfer_six (W L z baseBuild baseRead lfBuild lfRead y : Nat)
    (writes : baseBuild+2*L ≤ 4*W)
    (reads : baseRead ≤ W+z)
    (lfw : lfBuild ≤ baseBuild+L)
    (lfr : lfRead ≤ 2*baseRead)
    (certificate : 3*W+z ≤ 3*y) : lfBuild + lfRead + L ≤ 6*y := by omega

#print axioms sorted_put
#print axioms put_tail
#print axioms tail_append
#print axioms slack
#print axioms step_budget
#print axioms step_count
#print axioms read_count
#print axioms budget_cost
#print axioms count_cost
#print axioms incidence_sum
#print axioms cover_bound
#print axioms transfer_six
end LightestFirst
