import Std

/-!
A self-contained certificate for the interval-price screen. The oracle
answers do not have to be monotone. The *upper bound* for the answers
must be monotone, as follows from (R2) on old, proper suffixes.
This is an auxiliary theorem, separate from the additive controller.
-/
namespace MinSum.Intervals

abbrev Table := Nat → Nat
def Falls (a : Table) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → a j ≤ a i

/-- hi is known to be cheap. Keep an actually observed cheap right end. -/
def locate (p : Table) (a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if 5*p mid < 2*a then locate p a fuel lo mid
      else locate p a fuel (mid+1) hi
    else hi

theorem locate_spec {p : Table} {a fuel lo hi : Nat} (order : lo ≤ hi)
    (enough : hi-lo ≤ fuel) (cheap : 5*p hi < 2*a) :
    let k := locate p a fuel lo hi
    lo ≤ k ∧ k ≤ hi ∧ 5*p k < 2*a ∧
    ∀ j, lo ≤ j → j < k → ∃ l, j ≤ l ∧ l ≤ hi ∧ 2*a ≤ 5*p l := by
  induction fuel generalizing lo hi with
  | zero => simp only [locate]; exact ⟨order,Nat.le_refl _,cheap,fun _ _ _ => by omega⟩
  | succ fuel ih =>
    rw [locate]
    by_cases nonempty : lo < hi
    · rw [if_pos nonempty]
      let mid := (lo+hi)/2
      by_cases low : 5*p mid < 2*a
      · simp only [show (lo+hi)/2 = mid from rfl,if_pos low]
        obtain ⟨s,e,ok,before⟩ := ih (lo:=lo) (by omega) (by omega) low
        refine ⟨s,by omega,ok,?_⟩
        intro j hj jk
        obtain ⟨l,x,y,seen⟩ := before j hj jk
        exact ⟨l,x,by omega,seen⟩
      · simp only [show (lo+hi)/2 = mid from rfl,if_neg low]
        obtain ⟨s,e,ok,before⟩ := ih (lo:=mid+1) (by omega) (by omega) cheap
        refine ⟨by omega,e,ok,?_⟩
        intro j hj jk
        by_cases earlier : j ≤ mid
        · exact ⟨mid,earlier,by omega,by omega⟩
        exact before j (by omega) jk
    · rw [if_neg nonempty]
      exact ⟨order,Nat.le_refl _,cheap,fun _ _ _ => by omega⟩

/-- Compare loads only. No calls to the price oracle occur here. -/
def right (w : Table) (a : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i => if 64*a ≤ 65*w (i+1) then right w a fuel (i+1) else i

theorem right_spec {w : Table} {a : Nat} (fuel i : Nat) (initial : 64*a ≤ 65*w i) :
    let r := right w a fuel i
    i ≤ r ∧ r ≤ i+fuel ∧ 64*a ≤ 65*w r ∧
      (r < i+fuel → 65*w (r+1) < 64*a) := by
  induction fuel generalizing i with
  | zero => simp [right,initial]
  | succ fuel ih =>
    rw [right]
    split
    next yes =>
      obtain ⟨s,e,load,next⟩ := ih (i+1) yes
      exact ⟨by omega,by omega,load,fun h => next (by omega)⟩
    next no => exact ⟨Nat.le_refl _,by omega,initial,fun _ => by omega⟩

def scan (w p : Table) (n limit : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i =>
    if i < n ∧ limit < w i then
      let r := right w (w i) (n-1-i) i
      if 5*p r < 2*w r then some (locate p (w r) (r-i) i r)
      else scan w p n limit fuel (r+1)
    else none

def Sound (w p c : Table) (n limit i : Nat) (answer : Option Nat) :=
  (∀ k, answer = some k → i ≤ k ∧ k < n ∧ 5*p k < 2*w k) ∧
  ∀ j, i ≤ j → j < n →
    w j ≤ limit ∨ 128*w j ≤ 325*c j ∨ ∃ k, answer = some k ∧ k ≤ j

theorem bucket {w p c : Table} {n i j l r : Nat}
    (wl : Falls w n) (cl : Falls c n) (price : ∀ t, t < n → p t ≤ c t)
    (first : i ≤ j) (matchPrice : j ≤ l) (last : l < n)
    (near : 64*w i ≤ 65*w r) (paid : 2*w r ≤ 5*p l) :
    128*w j ≤ 325*c j := by
  have a := wl i j first (by omega)
  have b := cl j l matchPrice last
  have d := price l last
  omega

theorem scan_spec {w p c : Table} {n : Nat}
    (wl : Falls w n) (cl : Falls c n) (price : ∀ t, t < n → p t ≤ c t)
    (limit fuel i : Nat) (enough : n-i ≤ fuel) :
    Sound w p c n limit i (scan w p n limit fuel i) := by
  induction fuel generalizing i with
  | zero =>
    rw [scan]
    exact ⟨fun _ bad => by contradiction, fun _ _ _ => by omega⟩
  | succ fuel ih =>
    rw [scan]
    by_cases test : i < n ∧ limit < w i
    · rw [if_pos test]
      let r := right w (w i) (n-1-i) i
      obtain ⟨first,last,near,_⟩ :=
        right_spec (a:=w i) (w:=w) (n-1-i) i (by omega)
      change i ≤ r at first
      change r ≤ i+(n-1-i) at last
      change 64*w i ≤ 65*w r at near
      have stop : r < n := by omega
      by_cases cheap : 5*p r < 2*w r
      · simp only [show right w (w i) (n-1-i) i = r from rfl,if_pos cheap]
        let k := locate p (w r) (r-i) i r
        obtain ⟨beg,finish,low,before⟩ := locate_spec first (Nat.le_refl _) cheap
        change i ≤ k at beg
        change k ≤ r at finish
        change 5*p k < 2*w r at low
        have le := wl k r finish stop
        constructor
        · intro t ht
          have same : k=t := Option.some.inj ht
          subst t
          exact ⟨beg,by omega,by omega⟩
        · intro j hj jn
          by_cases early : j < k
          · obtain ⟨l,good,ls,pay⟩ := before j hj early
            exact Or.inr (Or.inl (bucket wl cl price hj good (by omega) near pay))
          exact Or.inr (Or.inr ⟨k,rfl,by omega⟩)
      · simp only [show right w (w i) (n-1-i) i = r from rfl,if_neg cheap]
        obtain ⟨valid,tail⟩ := ih (r+1) (by omega)
        constructor
        · intro k chosen
          obtain ⟨lo,hi,cheapK⟩ := valid k chosen
          exact ⟨by omega,hi,cheapK⟩
        · intro j hj jn
          by_cases here : j ≤ r
          · exact Or.inr (Or.inl (bucket wl cl price hj here stop near (by omega)))
          exact tail _ (by omega) jn
    · rw [if_neg test]
      refine ⟨fun _ bad => by contradiction,?_⟩
      intro j hj jn
      have drop := wl i j hj jn
      exact Or.inl (by omega)

/-- Exact output load on each suffix after removing the selected suffix. -/
def after (w : Table) (answer : Option Nat) (j : Nat) : Nat :=
  match answer with
  | none => w j
  | some k => w j - w k

theorem certificate {w p c : Table} {n : Nat}
    (wl : Falls w n) (cl : Falls c n) (price : ∀ t, t < n → p t ≤ c t)
    (limit : Nat) :
    let a := scan w p n limit n 0
    (∀ k, a = some k → k < n ∧ 5*p k < 2*w k) ∧
    ∀ j, j < n → after w a j ≤ limit ∨ 128*after w a j ≤ 325*c j := by
  obtain ⟨yes,result⟩ := scan_spec wl cl price limit n 0 (by omega)
  refine ⟨fun k hk => (yes k hk).2,?_⟩
  intro j inside
  have decrease : after w (scan w p n limit n 0) j ≤ w j := by
    unfold after
    split <;> omega
  rcases result j (Nat.zero_le _) inside with low|paid|⟨k,eq,earlier⟩
  · exact Or.inl (Nat.le_trans decrease low)
  · exact Or.inr (by omega)
  · have includeAll := wl k j earlier inside
    simp only [eq,after,Nat.sub_eq_zero_of_le includeAll]
    exact Or.inl (Nat.zero_le _)

#print axioms locate_spec
#print axioms right_spec
#print axioms certificate
end MinSum.Intervals
