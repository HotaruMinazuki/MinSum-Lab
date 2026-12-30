import Std

/-!
Local lemmas for WIDTH.md. These do not formalize the coupling or Jensen's
inequality. The asymmetric power comparison is in natural numbers.
-/
namespace WidthChecks

theorem capUnion (cap a b u : Nat) (h : u ≤ a+b) :
    min cap u ≤ min cap a+min cap b := by omega

theorem capDiminishing (cap ax ay bx by0 : Nat)
    (ordered : ax ≤ bx) (first : ax ≤ ay) (second : bx ≤ by0)
    (diminishing : by0+ax ≤ ay+bx) :
    min cap by0 + min cap ax ≤ min cap ay + min cap bx := by omega

theorem anchorDiminishing (cap ax bx : Nat)
    (ordered : ax ≤ bx) (bounded : bx ≤ cap) :
    cap-bx ≤ cap-ax := by omega

theorem sameOnSmall (k s : Nat) (h : s ≤ k) :
    min k s = s := by omega

theorem distinguisher (k s : Nat) :
    min k s ≠ s ↔ k < s := by omega

theorem lowerPrice (top load count : Nat)
    (under : count ≤ top) (inSum : count ≤ load) :
    count ≤ min top load := by omega

theorem oldCannotContainNew (born cut record : Nat)
    (issued : born ≤ cut) (new : cut < record) :
    ¬ record ≤ born := by omega

theorem derivativeBound (a i : Nat) :
    (a+1)^(i+1) ≤ (a+1)*a^i+i*(a+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have t : a*(i*(a+1)^i) ≤ i*(a+1)^(i+1) := by
      calc
        _ ≤ (a+1)*(i*(a+1)^i) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    calc
      (a+1)^(i+1+1) = a*(a+1)^(i+1)+(a+1)^(i+1) := by
        rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_comm _ a]
      _ ≤ a*((a+1)*a^i+i*(a+1)^i)+(a+1)^(i+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _
      _ = a*((a+1)*a^i)+a*(i*(a+1)^i)+(a+1)^(i+1) := by
        rw [Nat.mul_add]
      _ ≤ a*((a+1)*a^i)+i*(a+1)^(i+1)+(a+1)^(i+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left t _) _
      _ = _ := by rw [Nat.succ_mul i,Nat.pow_succ a]; ac_rfl

theorem halfBernoulli (q v : Nat) (pos : v > 0) (even : q = 2*v) :
    q^v ≤ 2*(q-1)^v := by
  have e : q-1+1 = q := by omega
  have b := derivativeBound (q-1) v
  rw [e,Nat.pow_succ,Nat.mul_comm _ q] at b
  have eq (x : Nat) : q*x = 2*(v*x) := by rw [even,Nat.mul_assoc]
  rw [eq,eq] at b
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm v 2]
  omega

theorem bernoulli (q v : Nat) (pos : v > 0) (even : q = 2*v) :
    q^q ≤ 4*(q-1)^q := by
  have step := halfBernoulli q v pos even
  have twice (x : Nat) : x^q = x^v*x^v := by
    have e : q = v+v := by omega
    exact (congrArg (fun z => x^z) e).trans (Nat.pow_add _ _ _)
  rw [twice,twice]
  calc
    _ ≤ (2*(q-1)^v)*(2*(q-1)^v) := Nat.mul_le_mul step step
    _ = _ := by change _ = (2*2)*_; ac_rfl

theorem powerGap (k c : Nat) (large : 256 < k) (positive : 0 < c) :
    4^(64*c) < k^(16*c) := by
  have split : 64*c = 4*(16*c) := by omega
  rw [split,Nat.pow_mul]
  exact Nat.pow_lt_pow_left large (by omega)

theorem numericalGap (k c : Nat) (large : 256 < k) (positive : 0 < c) :
    (k*k)^(16*c)*4^(64*c) < k^(48*c) := by
  calc
    _ < (k*k)^(16*c)*k^(16*c) :=
      Nat.mul_lt_mul_of_pos_left (powerGap k c large positive)
        (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
    _ = k^(16*c)*k^(16*c)*k^(16*c) := by rw [Nat.mul_pow]
    _ = _ := by
      rw [← Nat.pow_add,← Nat.pow_add]
      exact congrArg (fun n => k^n) (by omega)

theorem codeGap (k c v : Nat) (large : 256 < k) (positive : 0 < c)
    (even : k*k = 2*v) :
    (k*k)^(16*c)*(k*k)^((k*k)*(64*c))
      < k^(48*c)*(k*k-1)^((k*k)*(64*c)) := by
  have big : 1 < k*k := by
    have lo : 1*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.one_mul] at lo
    omega
  have good := bernoulli (k*k) v (by omega) even
  have powers := Nat.pow_le_pow_left good (64*c)
  rw [Nat.mul_pow 4] at powers
  rw [Nat.pow_mul (k*k) (k*k) (64*c), Nat.pow_mul (k*k-1) (k*k) (64*c)]
  calc
    _ ≤ (k*k)^(16*c) * (4^(64*c)*((k*k-1)^(k*k))^(64*c)) :=
      Nat.mul_le_mul_left _ powers
    _ = (k*k)^(16*c)*4^(64*c)*((k*k-1)^(k*k))^(64*c) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right (numericalGap k c large positive)
      (Nat.pow_pos (Nat.pow_pos (by omega)))

theorem expectedHits (k miss slow hidden : Nat)
    (sum : miss ≤ slow+hidden)
    (reads : 16*slow ≤ 9*k) (writes : 64*hidden ≤ 10*k) :
    32*miss ≤ 23*k := by omega

theorem probableHits (total above weighted : Nat)
    (below : 8*weighted ≤ total+7*above)
    (mean : 9*total ≤ 32*weighted) :
    5*total ≤ 28*above := by omega

theorem segmentCount (free paid split unit budget : Nat)
    (cuts : split ≤ free+paid) (cost : paid*unit ≤ budget) :
    split*unit ≤ free*unit+budget := by
  have b := Nat.mul_le_mul_right unit cuts
  rw [Nat.add_mul] at b
  omega

theorem omitAnchors (reads ordinary before : Nat)
    (oneEach : before + ordinary ≤ reads) :
    before ≤ reads-ordinary := by omega

theorem positiveFraction (w T p : Nat)
    (avg : 3*T ≤ 4*w) (hi : 2*w ≤ T+2*p) :
    T ≤ 4*p := by omega

#print axioms capUnion
#print axioms capDiminishing
#print axioms anchorDiminishing
#print axioms sameOnSmall
#print axioms distinguisher
#print axioms lowerPrice
#print axioms oldCannotContainNew
#print axioms derivativeBound
#print axioms halfBernoulli
#print axioms bernoulli
#print axioms powerGap
#print axioms numericalGap
#print axioms codeGap
#print axioms expectedHits
#print axioms probableHits
#print axioms segmentCount
#print axioms omitAnchors
#print axioms positiveFraction
end WidthChecks
