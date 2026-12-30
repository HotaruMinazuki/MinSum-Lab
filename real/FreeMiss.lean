import FreeAnswers

/-! Fixed request history and fixed coins. Average over all value tables
and the next uniform key from any sufficiently large remaining set.
All inequalities are finite cardinal arithmetic. -/
namespace Ticket.External
open Finset
noncomputable section

variable {K V S : Type} [Fintype K] [Fintype V] [Fintype S]
  [DecidableEq K] [DecidableEq S] {mem : Nat}
  {enc : (K → V) → S} {hits : S → Finset K} {out : S → K → V}

theorem unlikely (correct : Sound enc hits out) (v : 2 ≤ Fintype.card V)
    (space : Fintype.card S ≤ Fintype.card V ^ mem) (size : mem < Fintype.card K) :
    2 * (manyHits enc hits (mem+1)).card ≤ Fintype.card (K → V) := by
  rw [Fintype.card_fun]
  calc
    _ ≤ Fintype.card V * (Fintype.card S * Fintype.card V ^ (Fintype.card K - (mem+1))) :=
      Nat.mul_le_mul v (many correct (by omega) _)
    _ ≤ Fintype.card V * (Fintype.card V ^ mem * Fintype.card V ^ (Fintype.card K - (mem+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ space)
    _ = Fintype.card V ^ Fintype.card K := by
      rw [← pow_add,← pow_succ',show mem+(Fintype.card K-(mem+1))+1=Fintype.card K by omega]

def misses (enc : (K → V) → S) (hits : S → Finset K) (keys : Finset K) :=
  ∑ x : K → V, (keys \ hits (enc x)).card

theorem quarter (correct : Sound enc hits out) (v : 2 ≤ Fintype.card V)
    (space : Fintype.card S ≤ Fintype.card V ^ mem) {keys : Finset K}
    (enough : 2*mem < keys.card) :
    Fintype.card (K → V) * keys.card ≤ 4 * misses enc hits keys := by
  classical
  have nk : keys.card ≤ Fintype.card K := card_le_univ _
  have few := unlikely correct v space (by omega)
  let a := manyHits enc hits (mem+1)
  let low := (univ : Finset (K → V)) \ a
  have count : low.card+a.card=Fintype.card (K → V) := card_sdiff_add_card_eq_card (subset_univ a)
  have large : Fintype.card (K → V) ≤ 2*low.card := by
    change 2*a.card ≤ _ at few
    omega
  let charge := fun x => (keys \ hits (enc x)).card
  have lower : ∀ x ∈ low, keys.card ≤ 2*charge x := by
    intro x hx
    have short : ¬ mem+1 ≤ (hits (enc x)).card :=
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have split := card_sdiff_add_card_eq_card (s:=keys ∩ hits (enc x)) (t:=keys) inter_subset_left
    have small : (keys ∩ hits (enc x)).card ≤ (hits (enc x)).card := card_le_card inter_subset_right
    have eq : keys \ (keys ∩ hits (enc x)) = keys \ hits (enc x) := by
      ext i
      simp
    rw [eq] at split
    unfold charge
    omega
  have le := sum_bound low (fun _ => keys.card) (fun x => 2*charge x) lower
  rw [sum_const,nsmul_eq_mul,← mul_sum] at le
  simp only [Nat.cast_id] at le
  have all : ∑ x ∈ low, charge x ≤ misses enc hits keys := by
    have eq := sum_sdiff (f:=charge) (subset_univ a)
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq)
  have scaled := Nat.mul_le_mul_right keys.card large
  rw [Nat.mul_assoc] at scaled
  omega

#print axioms unlikely
#print axioms quarter
end
end Ticket.External
