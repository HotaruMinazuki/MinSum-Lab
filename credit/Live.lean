import Boundary

/-! Incremental controller for arbitrary nonnegative rational observations.
Only the present batch, the current charges and retained bank state enter
'update'. No replay or global common denominator is needed. -/
namespace Ticket.Machine.Raw.Fractional
open Scale

structure Live where
  seen : IDs
  grid : Nat
  pools : List Bank
deriving Repr

def empty : Live := ⟨[],1,[]⟩

def stepBanks (i d : Nat) (fresh : IDs) (fees : Nat → Fee) (bs : List Bank) :=
  finish (fun _ x => (fees x).units d) (fun t => if t = i*d then fresh else [])
    (i*d) bs d

def update (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) : Live :=
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map fees))
  let bs := c.pools.map (bank (d/c.grid))
  ⟨ids,d,stepBanks i d fresh fees bs⟩

def consume (p : Tape) (i : Nat) (c : Live) : List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let next := update c i fresh (p i)
    cover next.pools :: consume p (i+1) next xs

def onlineFees (xs : List IDs) (p : Tape) := consume p 0 empty xs

def context (xs : List IDs) (p : Tape) : Nat → Live
  | 0 => empty
  | i+1 => update (context xs p i) i (get xs i) (p i)

theorem arrived_step {xs : List IDs} {i : Nat} (inside : i < xs.length) :
    (xs.take i).flatten ++ get xs i = arrived xs i := by
  rw [arrived,List.take_succ_eq_append_getElem inside,List.flatten_append]
  simp [get,inside]

theorem resolution_step {xs : List IDs} {p : Tape} {i : Nat} (inside : i < xs.length) :
    resolution (xs.take (i+1)) p =
      Nat.lcm (resolution (xs.take i) p) (common ((arrived xs i).map (p i))) := by
  have len : (xs.take (i+1)).length = i+1 := by
    rw [List.length_take,Nat.min_eq_left inside]
  have old : (xs.take i).length = i := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)]
  apply Nat.dvd_antisymm
  · apply resolution_least
    intro j hj x hx
    rw [len] at hj
    rw [arrived_take hj] at hx
    by_cases same : j = i
    · subst j
      exact Nat.dvd_trans (common_dvd (List.mem_map.mpr ⟨x,hx,rfl⟩)) (Nat.dvd_lcm_right _ _)
    · have before : j < i := by omega
      rw [← arrived_take before] at hx
      exact Nat.dvd_trans (resolution_ok _ _ j (by omega) x hx) (Nat.dvd_lcm_left _ _)
  · apply Nat.lcm_dvd
    · have grows := resolution_grows (xs.take (i+1)) p i
      rwa [List.take_take,Nat.min_eq_left (Nat.le_succ i)] at grows
    · apply common_least
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact resolution_ok _ _ i (by omega) x (by rwa [arrived_take (Nat.lt_succ_self i)])

theorem segment_agrees {xs : List IDs} {p : Tape} {q : Nat}
    (pos : 0 < q) (i : Nat) (bs : List Bank) :
    stepBanks i q (get xs i) (p i) bs =
      finish (rates p q) (expand q (get xs)) (i*q) bs q := by
  apply finish_seen
  intro j lo hi
  have eq : j/q = i := by
    have a := (Nat.le_div_iff_mul_le pos).mpr lo
    have b := (Nat.div_lt_iff_lt_mul pos).mpr
      (show j < (i+1)*q by rw [Nat.succ_mul]; exact hi)
    omega
  constructor
  · rw [rates,eq]
    rfl
  · by_cases now : j = i*q
    · subst j
      simp [expand,Nat.mul_div_cancel i pos]
    · have other := (interior pos (show i*q+1 ≤ j by omega)
        (show j < (i+1)*q by rw [Nat.succ_mul]; exact hi)).2
      simp [expand,now,other]

theorem advance_grid {xs : List IDs} {p : Tape} {i q d : Nat} (pos : 0 < q)
    (up : 0 < d) (dvd : q ∣ d) (inside : i ≤ xs.length)
    (unique : valid xs) (fall : Decreasing xs p) (ok : Compatible (xs.take i) p q) :
    stepBanks i d (get xs i) (p i) ((banks xs p i q).map (bank (d/q))) =
      banks xs p (i+1) d := by
  have eq : q*(d/q) = d := Nat.mul_div_cancel' dvd
  have positive : 0 < d/q := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt up))
  have align := banks_scale pos positive inside unique fall ok
  rw [eq] at align
  rw [← align,segment_agrees up,banks,banks,Nat.succ_mul,finish_add,Nat.zero_add]

theorem context_ok {xs : List IDs} {p : Tape} (unique : valid xs) (fall : Decreasing xs p)
    {i : Nat} (inside : i ≤ xs.length) :
    context xs p i = ⟨(xs.take i).flatten,resolution (xs.take i) p,
      banks xs p i (resolution (xs.take i) p)⟩ := by
  induction i with
  | zero =>
    have res : resolution (xs.take 0) p = 1 := by rw [List.take_zero]; rfl
    rw [res,List.take_zero,context,banks,Nat.zero_mul]
    rfl
  | succ i ih =>
    have hi : i < xs.length := inside
    have le := Nat.le_of_lt hi
    have dvd : resolution (xs.take i) p ∣ resolution (xs.take (i+1)) p := by
      rw [resolution_step hi]
      exact Nat.dvd_lcm_left _ _
    have step := advance_grid (resolution_pos _ _) (resolution_pos _ _) dvd le
      unique fall (resolution_ok _ _)
    rw [context,ih le]
    simp only [update,arrived_step hi,← resolution_step hi,step]
    rfl

theorem consume_length (p : Tape) (xs : List IDs) (i : Nat) (c : Live) :
    (consume p i c xs).length = xs.length := by
  induction xs generalizing i c with
  | nil => rfl
  | cons x xs ih => rw [consume,List.length_cons,List.length_cons,ih]

theorem consume_view {p : Tape} {xs : List IDs} {i j : Nat} (inside : i+j < xs.length) :
    Path.view (consume p i (context xs p i) (xs.drop i)) j =
      cover (context xs p (i+j+1)).pools := by
  induction j generalizing i with
  | zero =>
    have now : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons now,consume,Nat.add_zero,context,
      get,List.getElem?_eq_getElem now]
    rfl
  | succ j ih =>
    have now : i < xs.length := by omega
    have next : update (context xs p i) i xs[i] (p i) = context xs p (i+1) := by
      rw [context,get,List.getElem?_eq_getElem now]
      rfl
    rw [List.drop_eq_getElem_cons now,consume,Path.view_succ,next,
      show i+j.succ = i+1+j by omega]
    exact ih (by omega)


theorem context_view {xs : List IDs} {p : Tape}
    (unique : valid xs) (fall : Decreasing xs p) {i : Nat} (inside : i < xs.length) :
    cover (context xs p (i+1)).pools = Path.view (replay xs p) i := by
  let q := resolution (xs.take (i+1)) p
  let d := resolution xs p
  let k := d/q
  have eq : q*k = d := Nat.mul_div_cancel' (resolution_grows xs p (i+1))
  have up : 0 < k := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt (resolution_pos _ _)))
  have aligned : banks xs p (i+1) (q*k) = (banks xs p (i+1) q).map (bank k) :=
    banks_scale (resolution_pos _ _) up inside unique fall (resolution_ok _ _)
  rw [eq] at aligned
  rw [context_ok unique fall inside]
  change cover (banks xs p (i+1) q) = Path.view (compute xs p d) i
  rw [← cover_banks (resolution_pos _ _) inside,aligned,cover_scale]

theorem onlineFees_eq {xs : List IDs} {p : Tape}
    (unique : valid xs) (fall : Decreasing xs p) :
    onlineFees xs p = stream xs p := by
  rw [stream_eq (resolution_pos _ _) unique fall (resolution_ok _ _)]
  have size : (onlineFees xs p).length = xs.length := consume_length _ _ _ _
  apply List.ext_getElem (size.trans (compute_length _ _ _).symm)
  intro j hj hk
  have inside : j < xs.length := by omega
  have direct := consume_view (xs:=xs) (p:=p) (i:=0) (j:=j) (by omega)
  rw [List.drop_zero,Nat.zero_add] at direct
  rw [← Path.view_get hj,← Path.view_get hk]
  exact direct.trans (context_view unique fall inside)

theorem onlineFees_five {xs : List IDs} {p : Tape}
    (unique : valid xs) (fall : Decreasing xs p) :
    Competitive xs (dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (onlineFees xs p) := by
  rw [onlineFees_eq unique fall]
  exact five unique fall

theorem onlineFees_causal {xs ys : List IDs} {p r : Tape} {n : Nat}
    (first : valid xs) (second : valid ys) (left : Decreasing xs p) (right : Decreasing ys r)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i,
      (p i x).num * (r i x).den = (r i x).num * (p i x).den) :
    (onlineFees xs p).take n = (onlineFees ys r).take n := by
  rw [onlineFees_eq first left,onlineFees_eq second right]
  exact stream_causal first second left right lh rh same seen

#print axioms context_ok
#print axioms onlineFees_eq
#print axioms onlineFees_five
#print axioms onlineFees_causal
end Ticket.Machine.Raw.Fractional

