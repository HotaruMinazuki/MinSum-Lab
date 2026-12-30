import DescriptorIO
import Resident

/-!
For every physical comparator only globally current rows even count
toward a build. There is no charge for moving superseded rows. It need
not represent them at all. The file overhead b(0) still applies to each
new all-stale file the comparator elects to build.
-/
namespace Ticket.LSM.Resident
open Machine Machine.Raw Machine.Leftist.View Continuum Dyadic
noncomputable section

def price (k : Schema) (xs : List IDs) (p : Fees) : Fees :=
  fun i x => if Fresh k (arrived xs i) x then p i x else 0

def Nonneg (k : Schema) (xs : List IDs) (p : Fees) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x → 0 ≤ p i x

def Declines (k : Schema) (xs : List IDs) (p : Fees) :=
  ∀ {x i j}, x ∈ arrived xs i → i ≤ j → j < xs.length →
    Fresh k (arrived xs j) x → p j x ≤ p i x

def expense (b : ℝ → Nat) (k : Schema) (xs : List IDs) (p : Fees) (cs : List Path.Frame) :=
  Retirement.writesFrom (Descriptor.blocks b k xs p) 0 [] cs + Path.reads cs

variable {k : Schema} {xs : List IDs} {p : Fees} {i : Nat} {f : IDs}

theorem feasible (nn : Nonneg k xs p) : Nonnegative xs (price k xs p) := by
  intro i hi x hx
  unfold price
  split
  · exact nn i hi x hx ‹_›
  · exact le_rfl

theorem falling (nn : Nonneg k xs p) (decay : Declines k xs p) :
    Continuum.Falling xs (price k xs p) := by
  intro x i j hx le hj
  by_cases live : Fresh k (arrived xs j) x
  · rw [price,price,if_pos live,if_pos (earlier (grow le) live)]
    exact decay hx le hj live
  · rw [price,if_neg live]
    exact feasible nn i (by omega) x hx

theorem keep_price (b : ℝ → Nat) (k : Schema) (xs : List IDs) (p : Fees) :
    Descriptor.blocks b k xs (price k xs p) = Descriptor.blocks b k xs p := by
  funext i H
  unfold Descriptor.blocks
  apply congrArg b
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  exact if_pos (Descriptor.mem_heads.mp hx).2

theorem global_sum (k : Schema) (p : Fees) (sub : f ⊆ arrived xs i) :
    (f.map (bill (some k) (price k xs p) i f)).sum =
      ((Descriptor.heads k (arrived xs i) f).map (p i)).sum := by
  have aux (ys : IDs) : (ys.map (bill (some k) (price k xs p) i f)).sum =
      ((Descriptor.heads k (arrived xs i) ys).map (p i)).sum := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      rw [List.map_cons,List.sum_cons,ih]
      by_cases live : Fresh k (arrived xs i) x
      · simp [Descriptor.heads,bill,price,live,earlier sub live]
      · simp [Descriptor.heads,bill,price,live]
  exact aux f

theorem lift_fee (ord : LSM.Ordered k xs) (u : valid xs) (hi : i < xs.length)
    (nd : f.Nodup) (sub : f ⊆ arrived xs i) (b : ℝ → Nat) (p : Fees) :
    Retirement.tariff b (some k) (price k xs p) i (older k xs f) =
      Descriptor.blocks b k xs p i f := by
  unfold Retirement.tariff Descriptor.blocks
  rw [global_sum k p (ordered_sub ord hi sub),permSum ((same_heads ord u sub nd).map (p i))]

theorem lift_writes (ord : LSM.Ordered k xs) (u : valid xs)
    (b : ℝ → Nat) (p : Fees) {cs : List Path.Frame}
    {t : Nat} (stop : t+cs.length ≤ xs.length) (prev : Path.Frame)
    (hold : ∀ j, ∀ hj : j < cs.length, At k xs (t+j) cs[j]) :
    Retirement.writesFrom (Retirement.tariff b (some k) (price k xs p)) t
      (lift k xs prev) (cs.map (lift k xs)) ≤
      Retirement.writesFrom (Descriptor.blocks b k xs p) t prev cs := by
  induction cs generalizing t prev with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have now : At k xs t c := hold 0 (Nat.zero_lt_succ _)
    have later : ∀ j, ∀ hj : j < cs.length, At k xs (t+1+j) cs[j] := by
      intro j hj
      rw [show t+1+j=t+(j+1) by omega]
      exact hold (j+1) (Nat.succ_lt_succ hj)
    rw [List.map_cons,Retirement.writesFrom,Retirement.writesFrom]
    apply Nat.add_le_add _ (ih (by omega) c later)
    let fee := Retirement.tariff b (some k) (price k xs p) t
    let bought := Path.New prev c
    calc
      _ ≤ total fee (bought.map (older k xs)) := by
        apply support (new_nodup k xs prev c)
        exact fun f hf _ => ⟨new_sub k xs prev c hf,Nat.le_refl _⟩
      _ = total (fun f => fee (older k xs f)) bought := by
        simp only [total,List.map_map,Function.comp_def]
      _ ≤ _ := by
        apply total_mono
        intro f hf
        obtain ⟨nd,sub⟩ := now.1 f (Path.mem_new.mp hf).1
        exact Nat.le_of_eq (lift_fee ord u (by omega) nd sub b p)

theorem transfer (ord : LSM.Ordered k xs) (u : valid xs)
    (b : ℝ → Nat) (p : Fees) {cs : List Path.Frame} (hold : Holds k xs cs) :
    Blocks.cost b (some k) (price k xs p) (cs.map (lift k xs)) ≤ expense b k xs p cs := by
  have bound := lift_writes (cs:=cs) (t:=0) ord u b p (by rw [Nat.zero_add,hold.1]) []
    (fun j hj => by rw [Nat.zero_add]; exact hold.2 j hj)
  rw [Retirement.same_bill] at bound
  exact Nat.add_le_add bound (shorter k xs cs)

#print axioms feasible
#print axioms falling
#print axioms global_sum
#print axioms transfer
end
end Ticket.LSM.Resident
