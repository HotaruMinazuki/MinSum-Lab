import Rational
import Theorem

/-! Arbitrary positive denominators for individual observations.
'stream' is a direct reference implementation. It may replay a prefix
to obtain the next output, and does not need a global denominator.
Runtime and memory are deliberately separate from the competitive cost. -/
namespace Ticket.Machine.Raw.Fractional

structure Fee where
  num : Nat
  den : Nat
  pos : 0 < den
deriving Repr

abbrev Tape := Nat → Nat → Fee

def Fee.units (a : Fee) (q : Nat) := a.num * (q / a.den)

def numerator (p : Tape) (q i x : Nat) := (p i x).units q

def Compatible (xs : List IDs) (p : Tape) (q : Nat) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i, (p i x).den ∣ q

def Decreasing (xs : List IDs) (p : Tape) :=
  ∀ {x i j}, x ∈ arrived xs i → i ≤ j → j < xs.length →
    (p j x).num * (p i x).den ≤ (p i x).num * (p j x).den

theorem Fee.exact_units {a : Fee} {q : Nat} (dvd : a.den ∣ q) :
    a.units q * a.den = a.num*q := by
  rw [units,Nat.mul_assoc,Nat.div_mul_cancel dvd]

theorem Fee.same {a b : Fee} {q d : Nat} (left : a.den ∣ q) (right : b.den ∣ d)
    (eq : a.num*b.den = b.num*a.den) : a.units q*d = b.units d*q := by
  apply Nat.mul_right_cancel (Nat.mul_pos a.pos b.pos)
  calc
    _ = a.units q*a.den*b.den*(d) := by ac_rfl
    _ = a.num*b.den*(q*d) := by rw [exact_units left]; ac_rfl
    _ = b.num*a.den*(q*d) := by rw [eq]
    _ = b.units d*b.den*a.den*q := by rw [exact_units right]; ac_rfl
    _ = _ := by ac_rfl

theorem Fee.le {a b : Fee} {q : Nat} (left : a.den ∣ q) (right : b.den ∣ q)
    (le : a.num*b.den ≤ b.num*a.den) : a.units q ≤ b.units q := by
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos a.pos b.pos)).mp
  calc
    _ = a.units q*a.den*b.den := by ac_rfl
    _ = a.num*b.den*q := by rw [exact_units left]; ac_rfl
    _ ≤ b.num*a.den*q := Nat.mul_le_mul_right q le
    _ = b.units q*b.den*a.den := by rw [exact_units right]; ac_rfl
    _ = _ := by ac_rfl

def observations (xs : List IDs) (p : Tape) :=
  (List.range xs.length).flatMap fun i => (arrived xs i).map (p i)

def common : List Fee → Nat
  | [] => 1
  | x::xs => Nat.lcm x.den (common xs)

theorem common_pos (fs : List Fee) : 0 < common fs := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt x.pos) (Nat.ne_of_gt ih))

theorem common_dvd {a : Fee} {fs : List Fee} (ha : a ∈ fs) : a.den ∣ common fs := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl|mem
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih mem) (Nat.dvd_lcm_right _ _)

theorem common_least {fs : List Fee} {q : Nat} (ok : ∀ a ∈ fs, a.den ∣ q) :
    common fs ∣ q := by
  induction fs with
  | nil => exact Nat.one_dvd _
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    exact Nat.lcm_dvd first (ih tail)

def resolution (xs : List IDs) (p : Tape) := common (observations xs p)

theorem resolution_pos (xs : List IDs) (p : Tape) : 0 < resolution xs p :=
  common_pos _

theorem resolution_ok (xs : List IDs) (p : Tape) : Compatible xs p (resolution xs p) := by
  intro i hi x hx
  exact common_dvd (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)

theorem resolution_least {xs : List IDs} {p : Tape} {q : Nat} (ok : Compatible xs p q) :
    resolution xs p ∣ q := by
  apply common_least
  intro a ha
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ok i (List.mem_range.mp hi) x hx

theorem grow {xs : List IDs} {i j : Nat} (le : i ≤ j) :
    arrived xs i ⊆ arrived xs j := by
  intro x hx
  obtain ⟨b,hb,mem⟩ := List.mem_flatten.mp hx
  exact List.mem_flatten.mpr
    ⟨b,(List.take_sublist_take_left (Nat.succ_le_succ le)).subset hb,mem⟩

theorem fall_units {xs : List IDs} {p : Tape} {q : Nat} (fall : Decreasing xs p)
    (ok : Compatible xs p q) : Falling xs (numerator p q) := by
  intro x i j hx ij stop
  exact Fee.le (ok j stop x (grow ij hx)) (ok i (by omega) x hx) (fall hx ij stop)

theorem arrived_take {xs : List IDs} {n i : Nat} (inside : i < n) :
    arrived (xs.take n) i = arrived xs i := by
  rw [arrived,arrived,List.take_take,Nat.min_eq_left inside]

theorem valid_take {xs : List IDs} (unique : valid xs) (n : Nat) : valid (xs.take n) := by
  have cut := congrArg List.flatten (List.take_append_drop n xs)
  rw [List.flatten_append] at cut
  unfold valid at unique
  rw [← cut] at unique
  exact (List.pairwise_append.mp unique).1

theorem fall_take {xs : List IDs} {p : Tape} (fall : Decreasing xs p) (n : Nat) :
    Decreasing (xs.take n) p := by
  intro x i j hx ij stop
  rw [List.length_take] at stop
  rw [arrived_take (by omega)] at hx
  exact fall hx ij (by omega)

theorem compatible_take {xs : List IDs} {p : Tape} {q : Nat}
    (ok : Compatible xs p q) (n : Nat) : Compatible (xs.take n) p q := by
  intro i hi x hx
  rw [List.length_take] at hi
  rw [arrived_take (by omega)] at hx
  exact ok i (by omega) x hx

theorem resolution_grows (xs : List IDs) (p : Tape) (n : Nat) :
    resolution (xs.take n) p ∣ resolution xs p :=
  resolution_least (compatible_take (resolution_ok xs p) n)


/-- An executable grid run. This definition needs no proof arguments. -/
def compute (xs : List IDs) (p : Tape) (q : Nat) : List Path.Frame :=
  Path.sample q xs.length
    (run (fun t => numerator p q (t/q)) (expand q (get xs)) 0 [] (xs.length*q))

def replay (xs : List IDs) (p : Tape) := compute xs p (resolution xs p)

/-- Recompute only from the available input at each query. 'i' is the
zero-based index of the query that is about to be answered. -/
def answer (xs : List IDs) (p : Tape) (i : Nat) :=
  Path.view (replay (xs.take (i+1)) p) i

def stream (xs : List IDs) (p : Tape) := (List.range xs.length).map (answer xs p)

theorem compute_eq {xs : List IDs} {p : Tape} {q : Nat} (pos : 0 < q)
    (fall : Decreasing xs p) (ok : Compatible xs p q) :
    compute xs p q =
      online (dynamic xs (numerator p q) (fall_units fall ok)) (get xs) q pos := rfl

theorem compute_length (xs : List IDs) (p : Tape) (q : Nat) :
    (compute xs p q).length = xs.length := Path.sample_length _ _ _ _

theorem compute_prefix {xs ys : List IDs} {p r : Tape} {q d n : Nat}
    (pos : 0 < q) (up : 0 < d)
    (first : valid xs) (second : valid ys) (left : Decreasing xs p) (right : Decreasing ys r)
    (okL : Compatible xs p q) (okR : Compatible ys r d)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i,
      (p i x).num * (r i x).den = (r i x).num * (p i x).den) :
    (compute xs p q).take n = (compute ys r d).take n := by
  rw [compute_eq pos left okL,compute_eq up right okR]
  apply rational_endpoint pos up first second lh rh same
  intro i hi x hx
  have eq : arrived xs i = arrived ys i := by
    rw [← arrived_take (xs:=xs) hi,← arrived_take (xs:=ys) hi,same]
  have hy : x ∈ arrived ys i := by rwa [← eq]
  exact Fee.same (okL i (by omega) x hx) (okR i (by omega) x hy) (seen i hi x hx)

theorem replay_prefix {xs : List IDs} {p : Tape} {q n : Nat}
    (pos : 0 < q) (unique : valid xs) (fall : Decreasing xs p)
    (ok : Compatible xs p q) (inside : n ≤ xs.length) :
    replay (xs.take n) p = (compute xs p q).take n := by
  have length : (xs.take n).length = n := by
    rw [List.length_take,Nat.min_eq_left inside]
  have h := compute_prefix (resolution_pos (xs.take n) p) pos
    (valid_take unique n) unique (fall_take fall n) fall (resolution_ok _ _) ok
    (n:=n) (Nat.le_of_eq length.symm) inside (by rw [List.take_take,Nat.min_self])
    (fun _ _ _ _ => rfl)
  rw [List.take_of_length_le (by rw [compute_length,length]; exact Nat.le_refl _)] at h
  exact h

theorem stream_eq {xs : List IDs} {p : Tape} {q : Nat}
    (pos : 0 < q) (unique : valid xs) (fall : Decreasing xs p)
    (ok : Compatible xs p q) : stream xs p = compute xs p q := by
  have len : (stream xs p).length = xs.length := by simp [stream]
  apply List.ext_getElem (len.trans (compute_length xs p q).symm)
  intro i hi hj
  have inside : i+1 ≤ xs.length := by omega
  unfold stream at hi ⊢
  rw [List.getElem_map,List.getElem_range,answer,replay_prefix pos unique fall ok inside,
    ← Path.view_get hj]
  simp [Path.view,List.getElem?_take]

theorem stream_causal {xs ys : List IDs} {p r : Tape} {n : Nat}
    (first : valid xs) (second : valid ys) (left : Decreasing xs p) (right : Decreasing ys r)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i,
      (p i x).num * (r i x).den = (r i x).num * (p i x).den) :
    (stream xs p).take n = (stream ys r).take n := by
  rw [stream_eq (resolution_pos _ _) first left (resolution_ok _ _),
      stream_eq (resolution_pos _ _) second right (resolution_ok _ _)]
  exact compute_prefix (resolution_pos _ _) (resolution_pos _ _) first second left right
    (resolution_ok _ _) (resolution_ok _ _) lh rh same seen

/-- The same concrete output is competitive in *every* common unit
exactly representing the observed fees. -/
theorem five_at {xs : List IDs} {p : Tape} {q : Nat}
    (pos : 0 < q) (unique : valid xs) (fall : Decreasing xs p) (ok : Compatible xs p q) :
    Competitive xs (dynamic xs (numerator p q) (fall_units fall ok)) q (stream xs p) := by
  rw [stream_eq pos unique fall ok]
  exact five_decreasing _ _ _ _ pos unique

theorem five {xs : List IDs} {p : Tape} (unique : valid xs) (fall : Decreasing xs p) :
    Competitive xs (dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (stream xs p) :=
  five_at (resolution_pos _ _) unique fall (resolution_ok _ _)

#print axioms resolution_grows
#print axioms stream_eq
#print axioms stream_causal
#print axioms five_at
#print axioms five
end Ticket.Machine.Raw.Fractional

