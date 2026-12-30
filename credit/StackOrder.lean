import Work

/-! A deadline stack keeps the optional zero archive at the front.
Positive roots are strictly ordered. This is a shape invariant and does
not use the competitive analysis. -/
namespace Ticket.Machine.Stack
open Scale Jump

def Earlier (b c : Bank) :=
  b.root.due ≤ c.root.due ∧ (b.root.mass ≠ 0 → b.root.due < c.root.due)

structure Ordered (t : Nat) (bs : List Bank) : Prop where
  sorted : bs.Pairwise Earlier
  zero : ∀ b ∈ bs, b.root.mass = 0 → b.root.due ≤ t

theorem nil_order (t : Nat) : Ordered t [] := ⟨.nil,by simp⟩

def gate (a : Harvest) (p : Nat → Nat) (t : Nat) :=
  if a.limit p = 0 then t else a.finish p t

theorem dormant {t : Nat} {b : Bank} (active : ¬ Sleeps t b) :
    (Harvest.wake t b).idle = [] ∧ b.root.due ≤ (Harvest.wake t b).start := by
  by_cases atRoot : b.root.due ≤ t
  · simp [Harvest.wake,atRoot]
  · have ready : mature t b.rest ≠ [] := by
      intro none
      apply active
      refine ⟨Nat.lt_of_not_ge atRoot,?_⟩
      intro f hf
      apply Nat.lt_of_not_ge
      intro low
      have hit := matured.mpr ⟨hf,low⟩
      rw [none] at hit
      contradiction
    simp [Harvest.wake,atRoot,ready]

theorem idle_info (t : Nat) (fresh : IDs) (bs : List Bank) :
    let a := takeAll t fresh bs
    a.idle.Sublist bs ∧ Quiet (t+1) a.idle ∧
    a.idle.length + total (awaken t) bs = bs.length := by
  induction bs with
  | nil => exact ⟨List.Sublist.refl _,by intro b h; contradiction,rfl⟩
  | cons b bs ih =>
    obtain ⟨sub,q,length⟩ := ih
    by_cases sl : Sleeps t b
    · have count : awaken t b = 0 := by
        have none : mature t b.rest = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro f hf
          simp [ripe,Nat.not_le_of_gt (sl.2 f hf)]
        simp [awaken,released,Nat.not_le_of_gt sl.1,none]
      simp only [takeAll,Harvest.plus,sleeps_wake sl,List.singleton_append,
        List.length_cons,total_cons,count]
      exact ⟨List.Sublist.cons₂ _ sub,quiet_cons.mpr ⟨sl,q⟩,by omega⟩
    · have count : awaken t b = 1 := by
        rcases wake_class sl with ⟨due,leaf⟩|many
        · simp [awaken,released,due]
        · have info := wake_balance t b
          by_cases r : released t b = 0
          · rw [r,awaken,if_pos r] at info
            omega
          · exact if_neg r
      simp only [takeAll,Harvest.plus,(dormant sl).1,List.nil_append,List.length_cons,
        total_cons,count]
      exact ⟨List.Sublist.cons _ sub,q,by omega⟩

theorem start_info {t : Nat} {bs : List Bank} (order : Ordered t bs) (fresh : IDs) :
    let a := takeAll t fresh bs
    t ≤ a.start ∧ (a.carry = 0 → a.start = t) ∧
      ∀ b ∈ bs, ¬ Sleeps t b → b.root.due ≤ a.start := by
  induction bs with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl,by simp⟩
  | cons b bs ih =>
    have tail : Ordered t bs :=
      ⟨(List.pairwise_cons.mp order.sorted).2,fun c hc => order.zero c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨time,absent,bound⟩ := ih tail
    have head : (Harvest.wake t b).carry = 0 → (Harvest.wake t b).start = t := by
      by_cases due : b.root.due ≤ t
      · simp [Harvest.wake,due]
      · have pos : b.root.mass ≠ 0 := fun zero => due (order.zero b List.mem_cons_self zero)
        by_cases sl : mature t b.rest = [] <;> simp [Harvest.wake,due,sl,pos]
    simp only [takeAll,Harvest.plus]
    refine ⟨by omega,?_,?_⟩
    · intro zero
      rw [head (by omega),absent (by omega),Nat.max_self]
    · intro c hc on
      rcases List.mem_cons.mp hc with rfl|mem
      · exact Nat.le_trans (dormant on).2 (Nat.le_max_left _ _)
      · exact Nat.le_trans (bound c mem on) (Nat.le_max_right _ _)

theorem gate_covers {t : Nat} {bs : List Bank} (order : Ordered t bs)
    (fresh : IDs) (p : Nat → Nat) :
    let d := gate (takeAll t fresh bs) p t
    t ≤ d ∧ ∀ b ∈ bs, ¬ Sleeps t b → b.root.due ≤ d := by
  obtain ⟨time,none,bound⟩ := start_info order fresh
  have enough : (takeAll t fresh bs).start ≤ gate (takeAll t fresh bs) p t := by
    rw [gate,Harvest.finish]
    split
    · next zero =>
      rw [Harvest.limit] at zero
      exact Nat.le_of_eq (none (by omega))
    · omega
  exact ⟨Nat.le_trans time enough,fun b hb awake => Nat.le_trans (bound b hb awake) enough⟩

theorem execute_order {t : Nat} {bs : List Bank} (order : Ordered t bs)
    (p : Nat → Nat) (fresh : IDs) :
    Ordered (t+1) (execute t p fresh bs) := by
  let a := takeAll t fresh bs
  obtain ⟨sub,quiet,_⟩ := idle_info t fresh bs
  have sleepy : a.idle.Pairwise Earlier := order.sorted.sublist sub
  have positive : ∀ b ∈ a.idle, b.root.mass ≠ 0 := by
    intro b hb zero
    have old := order.zero b (sub.subset hb) zero
    have new := (quiet b hb).1
    omega
  have same : Ordered (t+1) a.idle :=
    ⟨sleepy,fun b hb zero => False.elim (positive b hb zero)⟩
  change Ordered _ (assemble (a.root p t) a.pool a.idle)
  let r := a.root p t
  by_cases free : r.mass = 0
  · rw [assemble,if_pos free]
    split
    · exact same
    · have due : r.due = t+1 := by
        change a.limit p = 0 at free
        simp [r,Harvest.root,Harvest.finish,free]
      refine ⟨List.pairwise_cons.mpr ⟨?_,sleepy⟩,?_⟩
      · intro b hb
        change r.due ≤ b.root.due ∧ (r.mass ≠ 0 → _)
        exact ⟨due ▸ (quiet b hb).1,fun nz => False.elim (nz free)⟩
      · intro b hb zero
        rcases List.mem_cons.mp hb with rfl|mem
        · exact Nat.le_of_eq due
        · exact False.elim (positive b mem zero)
  · rw [assemble,if_neg free]
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ sleepy⟩,?_⟩
    · intro b hb
      have earlier := (outside.mp hb).2
      exact ⟨Nat.le_of_lt earlier,fun _ => earlier⟩
    · intro b hb zero
      rcases List.mem_cons.mp hb with rfl|mem
      · exact False.elim (free zero)
      · exact False.elim (positive b (outside.mp mem).1 zero)

theorem scale_order {t k : Nat} {bs : List Bank} (order : Ordered t bs)
    (pos : 0 < k) : Ordered (t*k) (bs.map (bank k)) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ order.sorted
    intro b c earlier
    refine ⟨Nat.mul_le_mul_right k earlier.1,?_⟩
    intro nz
    have pb : b.root.mass ≠ 0 := by
      intro zero
      apply nz
      simp [bank,chunk,zero]
    exact (Nat.mul_lt_mul_right pos).mpr (earlier.2 pb)
  · intro b hb zero
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have z : c.root.mass = 0 :=
      (Nat.mul_eq_zero.mp zero).resolve_right (Nat.ne_of_gt pos)
    exact Nat.mul_le_mul_right _ (order.zero c hc z)

theorem finish_order {t : Nat} {bs : List Bank} (order : Ordered t bs)
    (p : Nat → Nat → Nat) (ins : Nat → IDs) (n : Nat) :
    Ordered (t+n) (finish p ins t bs n) := by
  induction n generalizing t bs with
  | zero => exact order
  | succ n ih =>
    rw [finish,show t+n.succ = t+1+n by omega]
    exact ih (execute_order order _ _)


open Raw.Fractional

def LiveOrder (i : Nat) (c : Live) := 0 < c.grid ∧ Ordered (i*c.grid) c.pools

theorem live_order {c : Live} {i : Nat} (old : LiveOrder i c) (fresh : IDs)
    (fees : Nat → Fee) : LiveOrder (i+1) (fastUpdate c i fresh fees) := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  have positive : 0 < d := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt old.1) (Nat.ne_of_gt (common_pos _)))
  have eq : c.grid*(d/c.grid) = d := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have up : 0 < d/c.grid := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt positive))
  have step := scale_order old.2 up
  rw [Nat.mul_assoc,eq] at step
  refine ⟨positive,?_⟩
  change Ordered ((i+1)*d) (Jump.segment (fun x => (fees x).units d) (i*d) fresh
    (c.pools.map (bank (d/c.grid))) d)
  rw [Jump.segment_eq,Nat.succ_mul]
  exact finish_order step _ _ _

theorem context_order (xs : List IDs) (p : Tape) (i : Nat) :
    LiveOrder i (context xs p i) := by
  induction i with
  | zero => exact ⟨Nat.zero_lt_one,nil_order _⟩
  | succ i ih =>
    rw [context,← fastUpdate_eq]
    exact live_order ih _ _

#print axioms execute_order
#print axioms gate_covers
#print axioms live_order
#print axioms context_order
end Ticket.Machine.Stack

