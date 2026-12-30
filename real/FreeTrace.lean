import FreeMiss

/-! Aggregate over a uniform prefix of a random permutation of distinct
point queries. A decision may depend arbitrarily on the earlier keys.
Coins are fixed for this theorem. -/
namespace Ticket.External
open Finset
noncomputable section
variable {K V S : Type} [Fintype K] [Fintype V] [Fintype S]
  [DecidableEq K] [DecidableEq S]

def paths (r : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => r * paths (r-1) n

def traffic (state : List K → (K → V) → S) (hits : List K → S → Finset K)
    (past : List K) (keys : Finset K) : Nat → Nat
  | 0 => 0
  | n+1 => misses (state past) (hits past) keys * paths (keys.card-1) n +
      ∑ k ∈ keys, traffic state hits (k::past) (keys.erase k) n

theorem permutation {mem n : Nat} {state : List K → (K → V) → S}
    {hits : List K → S → Finset K} {out : List K → S → K → V}
    (correct : ∀ h, Sound (state h) (hits h) (out h)) (v : 2 ≤ Fintype.card V)
    (space : Fintype.card S ≤ Fintype.card V ^ mem)
    (past : List K) (keys : Finset K) (many : 2*mem+n ≤ keys.card) :
    Fintype.card (K → V) * paths keys.card n * n ≤ 4 * traffic state hits past keys n := by
  induction n generalizing past keys with
  | zero => simp [traffic]
  | succ n ih =>
    have now := quarter (correct past) v space (keys:=keys) (by omega)
    have each : ∀ k ∈ keys, Fintype.card (K → V) * paths (keys.card-1) n * n ≤
        4*traffic state hits (k::past) (keys.erase k) n := by
      intro k hk
      rw [← card_erase_of_mem hk]
      exact ih _ _ (by rw [card_erase_of_mem hk]; omega)
    have tails := sum_bound keys (fun _ => Fintype.card (K → V) * paths (keys.card-1) n * n)
      (fun k => 4*traffic state hits (k::past) (keys.erase k) n) each
    rw [sum_const,nsmul_eq_mul,← mul_sum] at tails
    simp only [Nat.cast_id] at tails
    have first := Nat.mul_le_mul_right (paths (keys.card-1) n) now
    rw [paths,traffic]
    linarith only [tails,first]

#print axioms permutation
end
end Ticket.External
