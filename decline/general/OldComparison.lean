import Std

/-!
Old suffixes only. The endpoints are natural numbers, indexed from one;
all cost and duration bounds are scaled by a common rational denominator.
The endpoints satisfy the defining earliest-maximum conditions exactly.
-/
namespace PreviousSample

structure Endpoints (m : Nat) (d f : Nat → Nat) : Prop where
  bounds : ∀ i, 1 ≤ i → i ≤ m → i ≤ f i ∧ f i ≤ d i ∧ d i ≤ m
  tail : ∀ i, 1 ≤ i → i ≤ m → d i = m → f i = m
  maximal : ∀ i, 1 ≤ i → i ≤ m → d i < m →
    ∀ j, i < j → j ≤ d i + 1 → f j ≤ f (f i + 1)
  earliest : ∀ i, 1 ≤ i → i ≤ m → d i < m →
    ∀ j, i < j → j ≤ f i → f j < f (f i + 1)

variable {d f : Nat → Nat} {m : Nat}

theorem barrier (q : Endpoints m d f) (s : Nat)
    (pos : 1≤s) (valid : s≤m) (existsNext : f s<m) :
    d s + 1 ≤ f (f s + 1) := by
  have basic := q.bounds s pos valid
  have nr := q.tail s pos valid
  have lim : d s < m := by omega
  have lower := q.bounds (d s + 1) (by omega) (by omega)
  have upper := q.maximal s pos valid lim (d s + 1) (by omega) (by omega)
  omega

theorem nestedAux (q : Endpoints m d f) (fuel : Nat) :
    ∀ (i j : Nat), 1≤i → i<j → j≤f i → i≤m → m≤i+fuel → f j≤f i := by
  induction fuel with
  | zero =>
    intro i j pos lt inn valid room
    have hi := q.bounds i pos valid
    omega
  | succ k ih =>
    intro i j pos lt inn valid room
    have hi := q.bounds i pos valid
    have hj := q.bounds j (by omega) (by omega)
    by_cases step : f i < f j
    · have nr := q.tail i pos valid
      have lim : d i < m := by omega
      have earlier := q.earliest i pos valid lim j lt inn
      have crossed := ih j (f i + 1) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
    · omega

theorem nested (q : Endpoints m d f) (i j : Nat)
    (pos : 1≤i) (valid : i≤m) (lt : i<j) (inn : j≤f i) :
    f j≤f i :=
  nestedAux q m i j pos lt inn valid (by omega)

/-- A record born at rank b is written at rank i precisely if it exists
and no surviving earlier stack interval starting at or after b blocks it. -/
def Write (f : Nat → Nat) (b i : Nat) : Prop :=
  b≤i ∧ ∀ k, b≤k → k<i → f k<i

theorem suffix (b c i : Nat) (ordered : b≤c) (born : c≤i)
    (first : Write f b i) : Write f c i := by
  refine ⟨born, ?_⟩
  intro k ck ki
  exact first.2 k (by omega) ki

/-- A sample lifetime with start s and endpoint j covers records born
no later than s. If sample i-1 supplies a record to the old part of
purchase i, the only possible purchase rank is f s + 1. -/
theorem old_contact (q : Endpoints m d f) (b s j i : Nat)
    (valid : 1≤s) (born : b≤s) (life : j≤d s)
    (later : s<i) (active : i≤j+1) (inside : i≤m)
    (written : Write f b i) :
    i=f s+1 := by
  have base := q.bounds s valid (by omega)
  have old := written.2 s born later
  have next := barrier q s valid (by omega) (by omega)
  by_cases long : f s + 1 < i
  · have late := written.2 (f s + 1) (by omega) long
    omega
  · omega

theorem one_contact (q : Endpoints m d f) (s j b₁ b₂ i₁ i₂ : Nat)
    (valid : 1≤s) (life : j≤d s)
    (birth₁ : b₁≤s) (later₁ : s<i₁) (active₁ : i₁≤j+1)
    (inside₁ : i₁≤m) (write₁ : Write f b₁ i₁)
    (birth₂ : b₂≤s) (later₂ : s<i₂) (active₂ : i₂≤j+1)
    (inside₂ : i₂≤m) (write₂ : Write f b₂ i₂) :
    i₁=i₂ := by
  have h₁ := old_contact q b₁ s j i₁ valid birth₁ life later₁ active₁ inside₁ write₁
  have h₂ := old_contact q b₂ s j i₂ valid birth₂ life later₂ active₂ inside₂ write₂
  exact h₁.trans h₂.symm

theorem real_interval (times : Nat → Nat) (ord : ∀ a b, a≤b → times a≤times b)
    (lo hi i j r : Nat) (before : lo≤times i) (after : times j≤hi)
    (first : i≤r) (last : r≤j) : lo≤times r ∧ times r≤hi := by
  have a := ord i r first
  have b := ord r j last
  omega

theorem segment (s finish latest e mass T bill : Nat)
    (start : s≤finish)
    (budget : 4*T+9*s=9*e)
    (test : 9*latest+4*mass≤9*e)
    (alarm : latest ≤ finish → 9*finish+4*mass≤9*e)
    (charge : bill ≤ mass) :
    bill+2*(finish-s) ≤ T ∧ 4*mass+9*(finish-s) ≤ 4*T := by
  by_cases h : latest ≤ finish
  · have := alarm h
    omega
  · omega

theorem conservation (W K B₀ P normal : Nat)
    (retired : normal+K≤W)
    (w : W≤B₀+P+normal)
    (pack : 7*P≤3*K) :
    K≤B₀+P ∧ 4*P≤3*B₀ := by omega

theorem compare (W P B B' R R' G atomFees rent B₀ : Nat)
    (offline : B'≤B) (offread : R'≤R)
    (orders : W≤B₀+P+atomFees+rent)
    (checks : 3*atomFees≤7*B')
    (windows : 3*rent+14*G≤14*R') :
    3*W+14*G≤3*B₀+3*P+7*B+14*R := by omega

theorem cost (W P V M₀ charged L ordinary bad G paid reads : Nat)
    (mass : 9*V+4*M₀≤4*(W+P))
    (durations : 14*ordinary≤14*V+3*W)
    (segments : 56*(charged+2*L)≤126*V+27*W+56*M₀)
    (grace : 9*bad≤4*M₀)
    (bw : paid≤W+P+charged)
    (rr : reads≤ordinary+2*L+bad+G) :
    504*(paid+reads)≤1583*W+1232*P+504*G := by omega

theorem guarantee (W P B₀ B R G alg : Nat)
    (birth : B₀≤B)
    (packets : 4*P≤3*B₀)
    (cmp : 3*W+14*G≤3*B₀+3*P+7*B+14*R)
    (algfee : 504*alg≤1583*W+1232*P+504*G) :
    864*alg≤12665*B+12664*R := by omega

#print axioms barrier
#print axioms nested
#print axioms suffix
#print axioms old_contact
#print axioms one_contact
#print axioms real_interval
#print axioms segment
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms guarantee
end PreviousSample
