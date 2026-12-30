import GuardRun

/-! Encode the first nonempty query's spare unit. The gate may sweep
at its left endpoint because the state is still empty there. -/
namespace Ticket.Machine.Guard
open Saving

def Timely (cut : Nat → Bool) (a b : Nat) := ∀ t, t < b → cut t = true → t ≤ a

theorem before {m : Model} {a b t : Nat} {s : Clocks} {bs : List Bank}
    {cut : Nat → Bool} (w : Window m a b) (gate : Timely cut a b)
    (early : t < b) (st : State m s t bs) :
    prepare cut m.price t bs = bs := by
  rw [prepare]
  split
  · rename_i yes
    have le := gate t early yes
    have all : ∀ x, t ≤ m.born x := by
      intro x
      by_cases old : m.born x < b
      · rw [w.only x old]; exact le
      · omega
    rw [empty_banks st all]
    rfl
  · rfl

theorem certify {m : Model} {a b : Nat} {ins : Nat → IDs}
    {cut : Nat → Bool} (w : Window m a b) (gate : Timely cut a b)
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    {t n capacity : Nat} {s : Clocks} {bs : List Bank}
    (st : Weak m s t bs) (stop : t+n = m.horizon) (room : mass (files bs) ≤ capacity)
    (full : t < b → State m s t bs) (small : t < b → (cover bs).length ≤ 1) :
    ∃ es last, Trace m s capacity es last ∧
      Path.totalFrom m 1 t (cover bs) (play cut m.price ins t bs n) + reserve a b t ≤
        5*(marks es).length + potential b t bs := by
  induction n generalizing t s bs capacity with
  | zero =>
    refine ⟨[],_,Trace.stop _ _,?_⟩
    have ends := w.inside
    rw [play,Path.totalFrom]
    unfold reserve
    omega
  | succ n ih =>
    have inside : t < m.horizon := by omega
    let e := event cut m t (ins t) bs
    let out := move cut m.price t (ins t) bs
    have arr := arrival t inside
    have step : Step m s t (ins t) bs out e := tick cut st arr inside
    have avail := step.amount
    have left := step.balance
    have after : mass (files out) ≤ capacity-e.removed+e.size := by omega
    have early_eq : t < b →
        out = advance m t (ins t) bs ∧ e = tag m t (ins t) bs := by
      intro early
      simp only [out,e,move,event,before w gate early (full early),advance]
      exact ⟨trivial,trivial⟩
    have old : t+1 < b → State m (e.next m s) (t+1) out := by
      intro early
      obtain ⟨actual,charge⟩ := early_eq (by omega)
      rw [actual,charge]
      exact (one_tick (full (by omega)) arr inside).next
    have tiny : t+1 < b → (cover out).length ≤ 1 := by
      intro early
      rw [(early_eq (by omega)).1]
      exact after_small w (by omega) (full (by omega)) arr (small (by omega))
    obtain ⟨es,last,trace,tail⟩ := ih step.next (by omega) after old tiny
    refine ⟨e::es,last,.step step.ok (by omega) trace,?_⟩
    have gain : Path.charge m 1 t (cover bs) (cover out) + reserve a b t +
        potential b (t+1) out ≤ 5*e.marks.length + reserve a b (t+1) + potential b t bs := by
      by_cases early : t < b
      · obtain ⟨same,receipt⟩ := early_eq early
        rw [same,receipt]
        exact step_bound w inside (full early) arr small
      · have paid := step.amortized
        unfold potential reserve
        rw [if_neg early,if_neg (show ¬t+1 < b by omega)]
        omega
    have count : (marks (e::es)).length = e.marks.length + (marks es).length := by simp [marks]
    change Path.totalFrom m 1 t (cover bs)
      (cover out :: play cut m.price ins (t+1) out n) + reserve a b t ≤ _
    rw [Path.totalFrom,count]
    omega

theorem margin {m : Model} {a b : Nat} {ins : Nat → IDs}
    {cut : Nat → Bool} (w : Window m a b) (gate : Timely cut a b)
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    {cs : List Column} (comp : Cover m cs) :
    Path.total m 1 (path cut m ins) + (b-a) ≤ 5*cost m cs := by
  obtain ⟨es,last,trace,paid⟩ := certify w gate arrival (t:=0) (n:=m.horizon)
    (capacity:=0) (weaken (initial m)) (Nat.zero_add _) (Nat.le_refl _)
    (fun _ => initial m) (fun _ => by decide)
  have low := issue_bound trace comp
  have nop : potential b 0 [] = 0 := by simp [potential,mass,debt]
  have spare : reserve a b 0 = b-a := by simp [reserve]
  rw [nop,spare,Nat.add_zero] at paid
  exact Nat.le_trans paid (Nat.mul_le_mul_left 5 low)

def boundary (q : Nat) (t : Nat) := decide (t%q = 0)

theorem timely {q : Nat} (pos : 0 < q) (i : Nat) :
    Timely (boundary q) (i*q) ((i+1)*q) := by
  intro t early gate
  have eq : t%q = 0 := of_decide_eq_true gate
  have small : t/q ≤ i := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr early)
  have h := Nat.mul_le_mul_right q small
  have exact := Nat.mod_add_div t q
  rw [eq,Nat.zero_add,Nat.mul_comm] at exact
  omega

#print axioms certify
#print axioms margin
#print axioms timely
end Ticket.Machine.Guard
