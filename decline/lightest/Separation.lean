import Std

/- Integer weights in the per-step transfer obstruction, DECLINE sections 1–2.
One low record costs 1. One target record costs h. Keep the target count
because the low records can be retired later. -/
namespace OneStep

structure Run where
  low : Nat
  big : Nat

def price (h : Nat) (x : Run) := x.low + h * x.big
def total (h : Nat) (xs : List Run) := (xs.map (price h)).sum
def reserve (h : Nat) (xs : List Run) :=
  (xs.map (fun f => if price h f < h then price h f else 0)).sum
def hits (xs : List Run) :=
  (xs.map (fun f => if f.big = 0 then 0 else 1)).sum

theorem reordered {xs ys : List Nat} (p : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem sum_join (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega

theorem all_low {h : Nat} {xs : List Run}
    (small : ∀ x ∈ xs, price h x < h) : reserve h xs = total h xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have s := small a (by simp)
    have b := ih (by intro x hx; exact small x (by simp [hx]))
    simp only [reserve, total,List.map_cons,List.sum_cons,if_pos s] at *
    omega

theorem cap {h : Nat} {xs : List Run} : reserve h xs ≤ total h xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [reserve,total,List.map_cons,List.sum_cons] at *
    split <;> omega

theorem positive {h : Nat} {xs : List Run} (live : 0 < reserve h xs) :
    ∃ y ∈ xs, price h y < h := by
  induction xs with
  | nil => simp [reserve] at live
  | cons x xs ih =>
    by_cases s : price h x < h
    · exact ⟨x,by simp,s⟩
    · have e : 0 < reserve h xs := by simpa [reserve,s] using live
      obtain ⟨y,hy,lt⟩ := ih e
      exact ⟨y,by simp [hy],lt⟩

theorem zero_hits {h : Nat} {xs : List Run}
    (small : ∀ x ∈ xs, price h x < h) : hits xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a := small x (by simp)
    have b := ih (by intro y hy; exact small _ (by simp [hy]))
    have z : x.big = 0 := by
      cases v : x.big with
      | zero => rfl
      | succ n => simp only [price,v,Nat.mul_succ] at a; omega
    simp only [hits,List.map_cons,List.sum_cons,if_pos z] at *
    omega

def AddBig (h limit : Nat) (xs ys : List Run) : Prop :=
  ∃ take keep : List Run, ∃ fresh : Run,
    xs.Perm (take ++ keep) ∧ ys.Perm (fresh :: keep) ∧
    (∀ x ∈ take, ∀ y ∈ keep, price h x ≤ price h y) ∧
    total h take ≤ limit ∧ 0 < fresh.big

theorem barrier {h limit : Nat} {xs ys : List Run}
    (step : AddBig h limit xs ys) (rich : limit < reserve h xs) :
    hits ys = hits xs + 1 ∧ reserve h xs ≤ reserve h ys + limit := by
  rcases step with ⟨take,keep,fresh,px,py,light,paid,pos⟩
  have rx : reserve h xs = reserve h take + reserve h keep := by
    unfold reserve
    rw [reordered (px.map _),List.map_append,sum_join]
  have ry : reserve h keep ≤ reserve h ys := by
    unfold reserve
    rw [reordered (py.map _),List.map_cons,List.sum_cons]
    omega
  have small := cap (h:=h) (xs:=take)
  obtain ⟨y,hy,lt⟩ := positive (h:=h) (xs:=keep) (by omega)
  have ht : hits take = 0 :=
    zero_hits (h:=h) (by intro x hx; exact Nat.lt_of_le_of_lt (light x hx y hy) lt)
  have z : fresh.big ≠ 0 := by omega
  constructor
  · unfold hits at *
    rw [reordered (px.map _),reordered (py.map _),List.map_append,sum_join,
        List.map_cons,List.sum_cons,if_neg z,ht]
    omega
  · omega

inductive Walk (h : Nat) : List Nat → List Run → List Run → Prop
  | nil (xs : List Run) : Walk h [] xs xs
  | cons {xs ys zs : List Run} {limit : Nat} {caps : List Nat} :
      AddBig h limit xs ys → Walk h caps ys zs → Walk h (limit :: caps) xs zs

theorem separate {h : Nat} {caps : List Nat} {xs ys : List Run}
    (path : Walk h caps xs ys) (rich : caps.sum < reserve h xs) :
    hits ys = hits xs + caps.length ∧ 0 < reserve h ys := by
  induction path with
  | nil => simp_all
  | @cons xs ys zs limit caps step _ ih =>
    simp only [List.sum_cons] at rich
    obtain ⟨a,b⟩ := barrier step (by omega)
    obtain ⟨d,e⟩ := ih (by omega)
    simp only [List.length_cons]
    omega

theorem counted (xs : List Run) : hits xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [hits,List.map_cons,List.sum_cons,List.length_cons] at *
    split <;> omega

theorem cannot_touch (h : Nat) (x : Run) (cost : Nat)
    (cheap : cost < h) (covers : h*x.big ≤ cost) : x.big = 0 := by
  cases v : x.big with
  | zero => rfl
  | succ n => rw [v, Nat.mul_succ] at covers; omega

#print axioms all_low
#print axioms barrier
#print axioms separate
#print axioms counted
#print axioms cannot_touch
end OneStep
