import Accelerated

/-! The potential counts both files and banks. Even an adoption that
does not absorb any prefix file loses one unit. -/
namespace Ticket.Machine.Jump
open Scale

def rank (bs : List Bank) := (files bs).length + bs.length
def saved (a : Harvest) := a.pool.length + rank a.idle

theorem rank_nil : rank [] = 0 := rfl

theorem rank_cons (b : Bank) (bs : List Bank) :
    rank (b::bs) = b.rest.length + 2 + rank bs := by
  simp only [rank,files_cons,List.length_cons,List.length_append]
  omega

theorem rank_add (bs cs : List Bank) : rank (bs++cs) = rank bs + rank cs := by
  simp only [rank,files_add,List.length_append]
  omega

theorem rank_map (k : Nat) (bs : List Bank) : rank (bs.map (bank k)) = rank bs := by
  simp [rank,files_scale]

theorem saved_plus (a b : Harvest) : saved (a.plus b) = saved a + saved b := by
  simp only [saved,Harvest.plus,List.length_append,rank_add]
  omega

theorem assemble_rank (r : Chunk) (fs : List Chunk) (bs : List Bank) :
    rank (assemble r fs bs) + (if r.mass = 0 then 0 else (takeIn r.due bs).length) ≤
      fs.length + rank bs + 2 := by
  by_cases zero : r.mass = 0
  · simp only [assemble,if_pos zero,Nat.add_zero]
    split
    · omega
    · rw [rank_cons]
      simp
      omega
  · let queue := ranked (fs ++ files (takeIn r.due bs))
    have adopt := (adopt_perm r.due bs).length_eq
    rw [List.length_append] at adopt
    have banks : (takeIn r.due bs).length + (leave r.due bs).length = bs.length := by
      rw [← List.length_append]
      exact (List.filter_append_perm (early r.due) bs).length_eq
    have len : queue.length = fs.length + (files (takeIn r.due bs)).length := by
      rw [← List.length_append]
      exact (ranked_perm _).length_eq
    have packing := congrArg List.length (packed_parts queue r.mass)
    rw [List.length_append] at packing
    simp only [assemble,if_neg zero,rank_cons]
    change (pack queue r.mass).2.length + 2 + rank (leave r.due bs)
      + (takeIn r.due bs).length ≤ _
    unfold rank
    omega

theorem output_rank (a : Harvest) (p : Nat → Nat) (t : Nat) :
    rank (a.output p t) ≤ saved a + 2 := by
  have h := assemble_rank (a.root p t) a.pool a.idle
  rw [Harvest.output,saved]
  omega

def Sleeps (t : Nat) (b : Bank) := t < b.root.due ∧ ∀ f ∈ b.rest, t < f.due

theorem quiet_cons {t : Nat} {b : Bank} {bs : List Bank} :
    Quiet (t+1) (b::bs) ↔ Sleeps t b ∧ Quiet (t+1) bs := by
  exact List.forall_mem_cons

theorem sleeps_wake {t : Nat} {b : Bank} (sl : Sleeps t b) :
    Harvest.wake t b = ⟨[],0,[],0,t,[],[b]⟩ := by
  have m : mature t b.rest = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    simp [ripe,Nat.not_le_of_gt (sl.2 f hf)]
  rw [Harvest.wake,if_neg (Nat.not_le_of_gt sl.1),if_pos m]

theorem wake_class {t : Nat} {b : Bank} (awake : ¬ Sleeps t b) :
    (b.root.due ≤ t ∧ b.rest = []) ∨ saved (Harvest.wake t b) + 3 ≤ b.rest.length+2 := by
  by_cases due : b.root.due ≤ t
  · by_cases leaf : b.rest = []
    · exact Or.inl ⟨due,leaf⟩
    · right
      rw [Harvest.wake,if_pos due]
      have pos : 0 < b.rest.length := List.length_pos_iff.mpr leaf
      change 0+3 ≤ _
      omega
  · right
    have existsDue : mature t b.rest ≠ [] := by
      intro empty
      apply awake
      refine ⟨Nat.lt_of_not_ge due,?_⟩
      intro f hf
      apply Nat.lt_of_not_ge
      intro low
      have mem := matured.mpr ⟨hf,low⟩
      rw [empty] at mem
      contradiction
    have enough := List.length_pos_iff.mpr existsDue
    have parts := (maturity_perm t b.rest).length_eq
    rw [List.length_append] at parts
    rw [Harvest.wake,if_neg due,if_neg existsDue]
    change (later t b.rest).length+0+3 ≤ _
    omega

theorem wake_two {t : Nat} {b : Bank} (awake : ¬ Sleeps t b) :
    saved (Harvest.wake t b)+2 ≤ b.rest.length+2 := by
  rcases wake_class awake with ⟨due,leaf⟩|many
  · rw [Harvest.wake,if_pos due]
    change 0+2 ≤ _
    omega
  · omega

def Plain (t : Nat) (a : Harvest) := a.held = [] ∧ a.carry = 0 ∧
  a.start = t ∧ a.pool = [] ∧ Quiet (t+1) a.idle

theorem harvest_class (t : Nat) (bs : List Bank) (active : ¬ Quiet (t+1) bs) :
    let a := takeAll t [] bs
    saved a + 2 ≤ rank bs ∧
      (rank bs ≤ saved a + 2 → Plain t a ∧ ∃ b ∈ bs, b.root.due ≤ t) := by
  induction bs with
  | nil => exact False.elim (active (by intro b hb; contradiction))
  | cons b bs ih =>
    simp only [takeAll,saved_plus,rank_cons]
    by_cases sleeping : Sleeps t b
    · have tail : ¬ Quiet (t+1) bs := fun h => active (quiet_cons.mpr ⟨sleeping,h⟩)
      obtain ⟨bound,sharp⟩ := ih tail
      have eq : saved (Harvest.wake t b) = b.rest.length+2 := by
        rw [sleeps_wake sleeping,saved,rank_cons,rank_nil]
        simp
      refine ⟨by omega,?_⟩
      intro high
      obtain ⟨⟨held,carry,start,pool,asleep⟩,c,hc,due⟩ := sharp (by omega)
      refine ⟨?_,c,List.mem_cons_of_mem _ hc,due⟩
      simp only [sleeps_wake sleeping,Plain,Harvest.plus,held,carry,start,pool,
        List.nil_append,List.singleton_append,Nat.zero_add,Nat.max_self]
      exact ⟨trivial,trivial,trivial,trivial,quiet_cons.mpr ⟨sleeping,asleep⟩⟩
    · have root := wake_two sleeping
      by_cases quiet : Quiet (t+1) bs
      · have stop := quiet_take quiet (Nat.lt_succ_self t)
        have eq : saved (takeAll t [] bs) = rank bs := by rw [stop,saved]; simp
        refine ⟨by omega,?_⟩
        intro high
        rcases wake_class sleeping with ⟨due,leaf⟩|many
        · refine ⟨?_,b,List.mem_cons_self,due⟩
          simp [Plain,Harvest.wake,due,Harvest.plus,stop,quiet]
        · omega
      · have more := (ih quiet).1
        exact ⟨by omega,by intro; omega⟩

theorem execute_rank (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) :
    rank (execute t p fresh bs) ≤ rank bs + 2 := by
  have bound : saved (takeAll t fresh bs) ≤ rank bs := by
    induction bs with
    | nil => exact Nat.le_refl _
    | cons b bs ih =>
      rw [takeAll,saved_plus,rank_cons]
      by_cases asleep : Sleeps t b
      · have root : saved (Harvest.wake t b) = b.rest.length+2 := by
          rw [sleeps_wake asleep,saved,rank_cons,rank_nil]
          simp
        omega
      · have := wake_two asleep
        omega
  exact Nat.le_trans (output_rank _ _ _) (Nat.add_le_add_right bound _)

theorem two_forced {t : Nat} {p : Nat → Nat} {b : Bank} {bs : List Bank}
    (head : ¬ Sleeps t b) (other : ¬ Quiet (t+1) bs) :
    rank (execute t p [] (b::bs)) < rank (b::bs) := by
  have a := wake_two head
  have c := (harvest_class t bs other).1
  have bound := output_rank (takeAll t [] (b::bs)) p t
  rw [takeAll,saved_plus] at bound
  rw [execute,takeAll,rank_cons]
  omega

theorem outer_forced {t : Nat} {p : Nat → Nat} {bs : List Bank}
    (busy : ¬ Quiet (t+1) bs) (roots : ∀ b ∈ bs, t < b.root.due) :
    rank (execute t p [] bs) < rank bs := by
  have bound := output_rank (takeAll t [] bs) p t
  rw [execute]
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨b,hb,low⟩ := ((harvest_class t bs busy).2 (Nat.le_trans high bound)).2
  exact Nat.not_le_of_gt (roots _ hb) low


def Front (t : Nat) (bs : List Bank) :=
  ∃ b rest, bs = b::rest ∧ b.rest = [] ∧
    (b.root.due ≤ t ∨ ∀ a ∈ rest, b.root.due < a.root.due)

def Critical (t : Nat) (bs : List Bank) :=
  (¬ Quiet (t+1) bs ∧ ∀ b ∈ bs, t < b.root.due) ∨
    ∃ b rest, bs = b::rest ∧ b.root.due ≤ t ∧ ¬ Quiet (t+1) rest

def Pivot (t : Nat) (bs : List Bank) :=
  ∃ b rest, bs = b::rest ∧ b.root.due ≤ t ∧ b.rest = [] ∧ Quiet (t+1) rest

theorem critical_rank {t : Nat} {bs : List Bank} (p : Nat → Nat) (heavy : Critical t bs) :
    rank (execute t p [] bs) < rank bs := by
  rcases heavy with ⟨busy,roots⟩|⟨b,rest,rfl,due,more⟩
  · exact outer_forced busy roots
  · exact two_forced (fun h => Nat.not_le_of_gt h.1 due) more

theorem front_cases {t : Nat} {bs : List Bank}
    (front : Front t bs) (busy : ¬ Quiet (t+1) bs) : Critical t bs ∨ Pivot t bs := by
  obtain ⟨b,rest,rfl,leaf,head⟩ := front
  by_cases due : b.root.due ≤ t
  · by_cases other : Quiet (t+1) rest
    · exact Or.inr ⟨b,rest,rfl,due,leaf,other⟩
    · exact Or.inl (Or.inr ⟨b,rest,rfl,due,other⟩)
  · refine Or.inl (Or.inl ⟨busy,?_⟩)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · omega
    · exact Nat.lt_trans (Nat.lt_of_not_ge due) (head.resolve_left due a mem)

theorem leave_all {t : Nat} {bs : List Bank} (none : (takeIn t bs).length = 0) :
    leave t bs = bs ∧ ∀ b ∈ bs, t < b.root.due := by
  have no := List.length_eq_zero_iff.mp none
  have roots : ∀ b ∈ bs, t < b.root.due := by
    intro b hb
    apply Nat.lt_of_not_ge
    intro before
    have mem := adopted.mpr ⟨hb,before⟩
    rw [no] at mem
    contradiction
  refine ⟨?_,roots⟩
  apply List.filter_eq_self.mpr
  intro b hb
  simp [early,Nat.not_le_of_gt (roots b hb)]

theorem unchanged {t : Nat} {p : Nat → Nat} {bs : List Bank}
    (busy : ¬ Quiet (t+1) bs) (same : rank bs ≤ rank (execute t p [] bs)) :
    let a := takeAll t [] bs
    let w := a.weight p
    (w = 0 ∧ Front (t+1) (execute t p [] bs)) ∨
      (execute t p [] bs = single a.out w (t+w)::a.idle ∧
        ∀ b ∈ a.idle, t+w < b.root.due) := by
  let a := takeAll t [] bs
  have bound : rank (a.output p t) ≤ saved a+2 := output_rank _ _ _
  have high : rank bs ≤ rank (a.output p t) := same
  have low : saved a+2 ≤ rank bs := (harvest_class t bs busy).1
  have plain : Plain t a := ((harvest_class t bs busy).2 (Nat.le_trans high bound)).1
  obtain ⟨held,carry,start,pool,_⟩ := plain
  have keep : saved a+2 ≤ rank (a.output p t) := Nat.le_trans low high
  let w := a.weight p
  have limit : a.limit p = w := by rw [Harvest.limit,carry,Nat.add_zero]
  by_cases zero : w = 0
  · have out : a.output p t = archive (t+1) a.out a.idle := by
      rw [zero_output _ (limit.trans zero),held,List.append_nil]
    have nonempty : a.out ≠ [] := by
      intro no
      rw [out,no,archive,if_pos rfl,saved,pool,List.length_nil] at keep
      omega
    refine Or.inl ⟨zero,?_⟩
    change Front _ (a.output p t)
    rw [out,archive,if_neg nonempty]
    exact ⟨_,_,rfl,rfl,Or.inl (Nat.le_refl _)⟩
  · have root : a.root p t = ⟨a.out,w,t+w⟩ := by
      rw [Harvest.root,Harvest.finish,limit,if_neg zero,held,List.append_nil,start]
    have cap := assemble_rank (a.root p t) a.pool a.idle
    rw [Harvest.output] at keep
    have size : (a.root p t).mass ≠ 0 := by rw [root]; exact zero
    rw [if_neg size] at cap
    unfold saved at keep
    have none : (takeIn (a.root p t).due a.idle).length = 0 := by omega
    rw [root] at none
    change (takeIn (t+w) a.idle).length = 0 at none
    obtain ⟨stay,roots⟩ := leave_all none
    have no := List.length_eq_zero_iff.mp none
    refine Or.inr ⟨?_,roots⟩
    change a.output p t = single a.out w (t+w)::a.idle
    simp [Harvest.output,root,assemble,zero,no,stay,pool,single,ranked,pack]

theorem busy_rank {t : Nat} {bs : List Bank} (p : Nat → Nat)
    (busy : ¬ Quiet (t+1) bs) : rank (execute t p [] bs) ≤ rank bs :=
  Nat.le_trans (output_rank _ _ _) (harvest_class t bs busy).1

theorem busy_front {t : Nat} {bs : List Bank} {p : Nat → Nat}
    (busy : ¬ Quiet (t+1) bs) (same : rank bs ≤ rank (execute t p [] bs)) :
    Front (t+1) (execute t p [] bs) := by
  rcases unchanged busy same with h|⟨eq,roots⟩
  · exact h.2
  · exact ⟨_,_,eq,rfl,Or.inr roots⟩

end Ticket.Machine.Jump

