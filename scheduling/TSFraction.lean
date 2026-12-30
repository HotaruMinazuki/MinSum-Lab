import TSJump

/-! One-pass fixed rational input. Each update reads only the newly
    arrived IDs and their own fractions, and stops at the next boundary. -/
namespace Ticket.Threshold.Cursor
open Machine Machine.Raw
open Machine.Raw.Fractional (Fee common common_pos common_dvd common_least valid_take)

abbrev Prices := Nat → Fee

def units (w : Prices) (q x : Nat) := (w x).units q

def denominator (xs : List IDs) (w : Prices) := common (xs.flatten.map w)

def Fits (xs : List IDs) (w : Prices) (q : Nat) := ∀ x ∈ xs.flatten, (w x).den ∣ q

structure Live where
  grid : Nat
  store : Store

def empty : Live := ⟨1,start⟩

def update (i : Nat) (c : Live) (batch : IDs) (w : Prices) : Live :=
  let q := Nat.lcm c.grid (common (batch.map w))
  let s := if q=c.grid then c.store else Dilate.store (q/c.grid) c.store
  ⟨q,step (units w q) i q batch s⟩

def feed (w : Prices) (i : Nat) (c : Live) : List IDs → List Path.Frame
  | [] => []
  | b::bs =>
    let u := update i c b w
    u.store.frame :: feed w (i+1) u bs

def stream (xs : List IDs) (w : Prices) := feed w 0 empty xs

def context (xs : List IDs) (w : Prices) : Nat → Live
  | 0 => empty
  | i+1 => update i (context xs w i) (Raw.get xs i) w

variable {xs ys : List IDs} {w v : Prices} {n q k i : Nat}

theorem denom_pos (xs : List IDs) (w : Prices) : 0<denominator xs w := common_pos _

theorem denom_ok (xs : List IDs) (w : Prices) : Fits xs w (denominator xs w) :=
  fun x hx => common_dvd (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem denom_min (fits : Fits xs w q) : denominator xs w ∣ q := by
  apply common_least
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  exact fits _ hx

theorem Fits.cut (fits : Fits xs w q) (i : Nat) : Fits (xs.take i) w q := by
  intro x hx
  apply fits
  obtain ⟨b,hb,mem⟩ := List.mem_flatten.mp hx
  exact List.mem_flatten.mpr ⟨b,(List.take_sublist i xs).subset hb,mem⟩

theorem denom_add (a b : List IDs) (w : Prices) :
    denominator (a++b) w=Nat.lcm (denominator a w) (denominator b w) := by
  apply Nat.dvd_antisymm
  · apply denom_min
    intro x hx
    rw [List.flatten_append,List.mem_append] at hx
    rcases hx with left|right
    · exact Nat.dvd_trans (denom_ok a w x left) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_trans (denom_ok b w x right) (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · apply denom_min
      intro x hx
      exact denom_ok _ w x (by rw [List.flatten_append]; exact List.mem_append_left _ hx)
    · apply denom_min
      intro x hx
      exact denom_ok _ w x (by rw [List.flatten_append]; exact List.mem_append_right _ hx)

theorem denom_step (w : Prices) (lt : i<xs.length) :
    denominator (xs.take (i+1)) w =
      Nat.lcm (denominator (xs.take i) w) (common ((Raw.get xs i).map w)) := by
  rw [List.take_succ_eq_append_getElem lt,denom_add]
  simp [Raw.get,lt,denominator]

theorem prefix_point {a b : Nat → Nat} (nz : 0<q)
    (seen : ∀ x ∈ (xs.take i).flatten, a x=b x) :
    point xs a q i=point xs b q i := by
  apply finish_seen
  intro j _ hi
  refine ⟨rfl,?_⟩
  intro x hx
  have lt := (Nat.div_lt_iff_lt_mul nz).mpr (show j<i*q by omega)
  have eq : Raw.get (xs.take i) (j/q)=Raw.get xs (j/q) := by
    simp [Raw.get,List.getElem?_take,lt]
  apply seen
  apply get_mem (i:=j/q)
  rw [eq]
  unfold expand at hx
  split at hx
  · exact hx
  · contradiction

theorem point_lift (nz : 0<q) (up : 0<k) (u : valid xs) (le : i≤xs.length)
    (fits : Fits (xs.take i) w q) :
    point xs (units w (q*k)) (q*k) i =
      Dilate.store k (point xs (units w q) q i) := by
  rw [← point_scale nz up u le]
  apply prefix_point (Nat.mul_pos nz up)
  intro x hx
  have dvd := fits x hx
  have plus : (w x).den ∣ q*k := Nat.dvd_mul_right_of_dvd dvd k
  change (w x).units (q*k)=(w x).units q*k
  apply Nat.mul_right_cancel (w x).pos
  rw [Fee.exact_units plus,Nat.mul_right_comm,Fee.exact_units dvd,Nat.mul_assoc]

theorem upgrade {d : Nat} (nz : 0<q) (up : 0<d) (dvd : q ∣ d)
    (u : valid xs) (le : i≤xs.length) (fits : Fits (xs.take i) w q) :
    (if d=q then point xs (units w q) q i
      else Dilate.store (d/q) (point xs (units w q) q i)) =
        point xs (units w d) d i := by
  split
  · rename_i same
    rw [same]
  · have eq : q*(d/q)=d := Nat.mul_div_cancel' dvd
    have big : 0<d/q := Nat.pos_of_ne_zero
      (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt up))
    have res := point_lift nz big u le fits
    rw [eq] at res
    exact res.symm

theorem context_ok (u : valid xs) (le : i≤xs.length) (w : Prices) :
    let d := denominator (xs.take i) w
    context xs w i=⟨d,point xs (units w d) d i⟩ := by
  induction i with
  | zero =>
    have one : denominator (xs.take 0) w=1 := rfl
    simp only [one,point,Nat.zero_mul]
    rfl
  | succ i ih =>
    have lt : i<xs.length := le
    have low := Nat.le_of_lt lt
    have dvd : denominator (xs.take i) w ∣ denominator (xs.take (i+1)) w := by
      rw [denom_step w lt]
      exact Nat.dvd_lcm_left _ _
    have eq := upgrade (denom_pos _ _) (denom_pos _ _) dvd u low (denom_ok _ w)
    rw [context,ih low]
    simp only [update,← denom_step w lt,eq,step_point _ _ _ (denom_pos _ _)]

#print axioms point_lift
#print axioms context_ok
end Ticket.Threshold.Cursor
