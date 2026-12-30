import Std

/-!
Finite-column algebra of the decreasing-weight packing argument, DUAL.md §§3,6.
Costs are integers measured in a common rational tick, with arbitrary positive
query charge. No structural theorem about optimal covers is assumed.
-/
namespace MinSumDual

abbrev Col := Nat → Int

/-- The value at i is the attained minimum over entries 0 through i. -/
def MinAt (H : Col) (i : Nat) (v : Int) : Prop :=
  (∀ j, j ≤ i → v ≤ H j) ∧ (∃ j, j ≤ i ∧ H j = v)

def Envelope (H P : Col) (n : Nat) : Prop :=
  ∀ i, i ≤ n → MinAt H i (P i)

def Rise (P Q : Col) (n : Nat) (unit : Int) : Prop :=
  ∀ i, i ≤ n → 0 ≤ Q i - P i ∧ Q i - P i ≤ unit ∧
    ∀ j, i ≤ j → j ≤ n → Q j - P j ≤ Q i - P i

def Sorted (A : Col) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j ≤ n → A i ≤ A j

def Bias (H C : Col) : Col := fun i => H i + C i

theorem minimum_exists (H : Col) (i : Nat) : ∃ v, MinAt H i v := by
  induction i with
  | zero =>
    refine ⟨H 0, ?_, 0, Nat.le_refl _, rfl⟩
    intro j hj
    rw [show j = 0 by omega]
    exact Int.le_refl _
  | succ i ih =>
    obtain ⟨v, lower, j, hj, eq⟩ := ih
    by_cases smaller : H (i+1) < v
    · refine ⟨H (i+1), ?_, i+1, Nat.le_refl _, rfl⟩
      intro k hk
      by_cases last : k = i+1
      · rw [last]
        exact Int.le_refl _
      · have := lower k (by omega)
        omega
    · refine ⟨v, ?_, j, by omega, eq⟩
      intro k hk
      by_cases last : k = i+1
      · rw [last]
        omega
      · exact lower k (by omega)

theorem MinAt.unique {H : Col} {i : Nat} {v w : Int}
    (m : MinAt H i v) (m' : MinAt H i w) : v = w := by
  obtain ⟨j, hj, eq⟩ := m.2
  obtain ⟨k, hk, eq'⟩ := m'.2
  have := m.1 k hk
  have := m'.1 j hj
  omega

theorem Envelope.shorten {n : Nat} {H P : Col}
    (e : Envelope H P (n+1)) : Envelope H P n :=
  fun i hi => e i (by omega)

theorem bias_envelope {n : Nat} {H P C M : Col}
    (raw : Envelope H P n) (mono : Sorted C n)
    (env : Envelope (Bias H C) M n) : Envelope (Bias P C) M n := by
  intro i hi
  have low : ∀ j, j ≤ i → M i ≤ P j + C j := by
    intro j hj
    obtain ⟨k, hk, eq⟩ := (raw j (by omega)).2
    have col := mono k j hk (by omega)
    have v := (env i hi).1 k (by omega)
    unfold Bias at v
    omega
  refine ⟨low, ?_⟩
  obtain ⟨j, hj, eq⟩ := (env i hi).2
  have v := low j hj
  have p := (raw j (by omega)).1 j (Nat.le_refl _)
  refine ⟨j, hj, ?_⟩
  unfold Bias at *
  omega

theorem min_rise {n : Nat} {unit : Int} {P Q C M N : Col}
    (rise : Rise P Q n unit)
    (old : Envelope (Bias P C) M n) (now : Envelope (Bias Q C) N n) :
    Rise M N n unit := by
  intro i hi
  obtain ⟨a, ha, ea⟩ := (now i hi).2
  obtain ⟨b, hb, eb⟩ := (old i hi).2
  have deltaA := rise a (by omega)
  have deltaB := rise b (by omega)
  have oa := (old i hi).1 a ha
  have nb := (now i hi).1 b hb
  unfold Bias at ea eb oa nb
  refine ⟨by omega, by omega, ?_⟩
  intro j ij hj
  obtain ⟨d, hd, ed⟩ := (old j hj).2
  have na := (now j hj).1 a (by omega)
  have nd := (now j hj).1 d hd
  unfold Bias at ed na nd
  by_cases before : d ≤ i
  · have od := (old i hi).1 d before
    unfold Bias at od
    omega
  · have := deltaA.2.2 d (by omega) (by omega)
    omega

theorem fixed_bias_rise {n : Nat} {unit : Int} {H K P Q C M N : Col}
    (mono : Sorted C n) (rawOld : Envelope H P n) (rawNow : Envelope K Q n)
    (rise : Rise P Q n unit)
    (old : Envelope (Bias H C) M n) (now : Envelope (Bias K C) N n) :
    Rise M N n unit :=
  min_rise rise (bias_envelope rawOld mono old) (bias_envelope rawNow mono now)

/-- New raw slack while the added piece is live; m is D(t) minus its weight. -/
def Charged (H D : Col) (m : Int) : Col :=
  fun a => H a - max 0 (m - D a)

def Shift (M : Col) (m : Int) : Col := fun a => M a - m

theorem live_formula {n : Nat} {H D M : Col} (nonneg : ∀ a, a ≤ n → 0 ≤ H a)
    (mono : Sorted D n) (e : Envelope (Bias H D) M n) :
    Envelope (Charged H D (M n)) (Shift M (M n)) n := by
  intro a ha
  obtain ⟨v, hv, ev⟩ := (e n (Nat.le_refl _)).2
  have small : ∀ u, u ≤ a → M a - M n ≤ H u := by
    intro u hu
    have pos := nonneg u (by omega)
    by_cases inside : v ≤ a
    · have bound := (e a ha).1 v inside
      omega
    · have dv := mono u v (by omega) hv
      have pv := nonneg v hv
      have bound := (e a ha).1 u hu
      unfold Bias at *
      omega
  have low : ∀ u, u ≤ a → M a - M n ≤ Charged H D (M n) u := by
    intro u hu
    have first := small u hu
    have second := (e a ha).1 u hu
    unfold Bias at second
    unfold Charged
    omega
  refine ⟨low, ?_⟩
  obtain ⟨u, hu, eu⟩ := (e a ha).2
  have lower := low u hu
  refine ⟨u, hu, ?_⟩
  unfold Bias at eu
  unfold Shift Charged at *
  omega

theorem live_nonnegative {n : Nat} {H D M : Col} (nonneg : ∀ a, a ≤ n → 0 ≤ H a)
    (e : Envelope (Bias H D) M n) : ∀ a, a ≤ n → 0 ≤ Charged H D (M n) a := by
  intro a ha
  have := nonneg a ha
  have := (e n (Nat.le_refl _)).1 a ha
  unfold Charged Bias at *
  omega

/-- Appending one endpoint preserves nonnegative, bounded increments, and
    non-increasing increments as the cut moves to the right. -/
theorem live_tick {n : Nat} {unit w : Int} {H K P Q D M N : Col}
    (price : 0 ≤ w) (last : 0 ≤ K (n+1)) (prior : D (n+1) = w + M n)
    (ordered : Sorted D n) (rawOld : Envelope H P n) (rawNow : Envelope K Q (n+1))
    (rise : Rise P Q n unit)
    (old : Envelope (Bias H D) M n) (now : Envelope (Bias K D) N (n+1)) :
    0 ≤ N (n+1) - M n ∧ N (n+1) - M n ≤ unit ∧
    Rise (Shift M (M n)) (Shift N (N (n+1))) n unit := by
  have grow := fixed_bias_rise ordered rawOld rawNow.shorten rise old now.shorten
  have lower := grow n (Nat.le_refl _)
  have lo : M n ≤ N (n+1) := by
    obtain ⟨u, hu, eq⟩ := (now (n+1) (Nat.le_refl _)).2
    by_cases latest : u = n+1
    · subst u
      unfold Bias at eq
      omega
    · have bound := (now n (by omega)).1 u (by omega)
      omega
  have hi : N (n+1) ≤ N n := by
    obtain ⟨u, hu, eq⟩ := (now n (by omega)).2
    have := (now (n+1) (Nat.le_refl _)).1 u (by omega)
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro i hi'
  have x := grow i hi'
  have y := x.2.2 n hi' (Nat.le_refl _)
  unfold Shift
  refine ⟨by omega, by omega, ?_⟩
  intro j hj jn
  have := x.2.2 j hj jn
  omega

def FrozenBias (D : Col) (m : Int) : Col := fun i => -max 0 (m - D i)

theorem frozen_sorted {n : Nat} {D : Col} (mono : Sorted D n) (m : Int) :
    Sorted (FrozenBias D m) n := by
  intro i j ij jn
  have := mono i j ij jn
  unfold FrozenBias
  omega

theorem tight_witness {n : Nat} {H D M : Col} (nonneg : ∀ a, a ≤ n → 0 ≤ H a)
    (e : Envelope (Bias H D) M n) (w : Int) :
    ∃ a, a ≤ n ∧ Charged H D (M n) a = 0 ∧ w ≤ w + M n - D a := by
  obtain ⟨a, ha, eq⟩ := (e n (Nat.le_refl _)).2
  have := nonneg a ha
  unfold Bias at eq
  refine ⟨a, ha, ?_, by omega⟩
  unfold Charged
  omega

/-- Two adjacent, simultaneous live pieces agree with a single joined piece
    after taking prefix minima. The prefixes D,V encode values at time a-1. -/
theorem split_identity {n : Nat} {H D V M N J : Col}
    (first : Envelope (Bias H D) M n)
    (second : Envelope (Bias (Shift M (M n)) V) N n)
    (joined : Envelope (Bias H (fun a => D a + V a)) J n)
    (mono : Sorted V n) :
    ∀ a, a ≤ n → N a = J a - M n := by
  intro a ha
  obtain ⟨r, hr, er⟩ := (second a ha).2
  obtain ⟨s, hs, es⟩ := (first r (by omega)).2
  have order := mono s r hs (by omega)
  have one := (joined a ha).1 s (by omega)
  obtain ⟨q, hq, eq⟩ := (joined a ha).2
  have two := (second a ha).1 q hq
  have three := (first q (by omega)).1 q (Nat.le_refl _)
  dsimp only [Bias, Shift] at er es one eq two three
  omega

theorem split_causal_step {n : Nat} {H D V M N J : Col}
    (first : Envelope (Bias H D) M n)
    (second : Envelope (Bias (Shift M (M n)) V) N n)
    (joined : Envelope (Bias H (fun a => D a + V a)) J n)
    (mono : Sorted V n) (u v : Int) :
    (u + M n) + (v + N n) = u + v + J n ∧
      ∀ a, a ≤ n → Shift N (N n) a = Shift J (J n) a := by
  have e := split_identity first second joined mono
  have last := e n (Nat.le_refl _)
  refine ⟨by omega, ?_⟩
  intro a ha
  have := e a ha
  unfold Shift
  omega

/-- A finite sum over pieces, with prices scaled by a common tick. -/
def total (v : Col) : Nat → Int
  | 0 => 0
  | n+1 => total v n + v n

theorem tight_payment (w live y : Col) (n : Nat)
    (pay : ∀ i, i < n → live i ≤ y i)
    (drop : ∀ i, i < n → live i ≤ w i) :
    total live n + total (fun i => max 0 (y i - w i)) n ≤ total y n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have step := ih (fun i hi => pay i (by omega)) (fun i hi => drop i (by omega))
    have := pay n (by omega)
    have := drop n (by omega)
    simp only [total]
    omega

theorem root_cost_bound (w live y : Col) (n : Nat) (rent : Int)
    (pay : ∀ i, i < n → live i ≤ y i)
    (drop : ∀ i, i < n → live i ≤ w i)
    (tight : total (fun i => max 0 (y i - w i)) n = rent) :
    total w n + rent ≤ total y n + (total w n - total live n) := by
  have := tight_payment w live y n pay drop
  omega

theorem aggregate_positive_part (x : Col) (n : Nat) :
    max 0 (total x n) ≤ total (fun i => max 0 (x i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    omega

theorem earliest_tight_monotone {n a b : Nat} {H K P Q : Col} {unit : Int}
    (old : Envelope H P n) (now : Envelope K Q (n+1))
    (rise : Rise P Q n unit)
    (before : ∀ i, i < a → 0 < H i)
    (first : a ≤ n) (last : b ≤ n+1) (tight : K b = 0) : a ≤ b := by
  by_cases ok : a ≤ b
  · exact ok
  · obtain ⟨i, hi, eq⟩ := (old b (by omega)).2
    have pos := before i (by omega)
    have lower := (rise b (by omega)).1
    have bound := (now b last).1 b (Nat.le_refl _)
    omega

#print axioms minimum_exists
#print axioms fixed_bias_rise
#print axioms live_formula
#print axioms live_nonnegative
#print axioms live_tick
#print axioms frozen_sorted
#print axioms tight_witness
#print axioms split_causal_step
#print axioms root_cost_bound
#print axioms aggregate_positive_part
#print axioms earliest_tight_monotone
end MinSumDual
