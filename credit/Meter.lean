import Events

namespace Ticket.Machine.Jump
open Scale

/-- Number of calls to choose in the recursion defining fast. -/
def jumps (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) : Nat :=
  if more : 0 < n then
    let m := choose p t n more bs
    1 + jumps p (t+m.ticks) m.after (n-m.ticks)
  else 0
termination_by n
decreasing_by exact shrink _

def meter (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :=
  jumps p t bs n + 7 * rank (fast p t bs n)

theorem terminal (p : Nat → Nat) (t : Nat) (bs : List Bank) :
    meter p t bs 0 = 7 * rank bs := by
  rw [meter,jumps,fast]
  simp

theorem charge {n : Nat} (more : 0 < n) (p : Nat → Nat) (t : Nat) (bs : List Bank) :
    let m := choose p t n more bs
    meter p t bs n = 1 + meter p (t+m.ticks) m.after (n-m.ticks) := by
  rw [meter,jumps,fast,dif_pos more,dif_pos more,Nat.add_assoc]
  rfl

theorem gap_cost {t n : Nat} {bs : List Bank} (p : Nat → Nat)
    (more : 0 < n) (quiet : Quiet (t+1) bs) :
    meter p t bs n = 1 + meter p (t+span t n bs) bs (n-span t n bs) := by
  have sl := (span_pos more).mpr quiet
  rw [charge more]
  simp only [choose,dif_pos sl]

theorem event_cost {t n : Nat} {bs : List Bank} (p : Nat → Nat)
    (more : 0 < n) (busy : ¬ Quiet (t+1) bs) (ordinary : ¬ Pivot t bs) :
    meter p t bs n = 1 + meter p (t+1) (execute t p [] bs) (n-1) := by
  have no : ¬ 0 < span t n bs := Nat.not_lt_of_ge (Nat.le_of_eq (span_zero busy))
  rw [charge more]
  cases bs with
  | nil => exact False.elim (busy (by intro b hb; contradiction))
  | cons b rest =>
    by_cases ready : b.root.due ≤ t ∧ b.rest = []
    · have off : ¬ 0 < span t n rest := fun h =>
        ordinary ⟨b,rest,rfl,ready.1,ready.2,(span_pos more).mp h⟩
      simp only [choose,dif_neg no,turn,dif_pos ready,dif_neg off,once]
    · simp only [choose,dif_neg no,turn,dif_neg ready,once]

theorem critical_event {t : Nat} {bs : List Bank} (hard : Critical t bs) :
    ¬ Quiet (t+1) bs ∧ ¬ Pivot t bs := by
  rcases hard with ⟨busy,roots⟩|⟨b,rest,rfl,due,other⟩
  · refine ⟨busy,?_⟩
    rintro ⟨b,rest,rfl,due,_⟩
    exact Nat.not_le_of_gt (roots b List.mem_cons_self) due
  · refine ⟨busy_head due,?_⟩
    rintro ⟨a,xs,eq,_,_,quiet⟩
    obtain ⟨_,rfl⟩ := List.cons.inj eq
    contradiction

theorem archive_cost {t n : Nat} {p : Nat → Nat} {b : Bank} {rest : List Bank}
    (more : 0 < n) (due : b.root.due ≤ t) (leaf : b.rest = [])
    (idle : Quiet (t+1) rest) (free : total p b.main.xs = 0) :
    let d := span t n rest
    meter p t (b::rest) n = 1 + meter p (t+d) (archive (t+d) b.main.xs rest) (n-d) := by
  have no : ¬ 0 < span t n (b::rest) :=
    Nat.not_lt_of_ge (Nat.le_of_eq (span_zero (busy_head due)))
  have ready := And.intro due leaf
  have awake := (span_pos more).mpr idle
  rw [charge more]
  simp only [choose,dif_neg no,turn,dif_pos ready,dif_pos awake,dif_pos free]

theorem renewal_cost {t n : Nat} {p : Nat → Nat} {b : Bank} {rest : List Bank}
    (more : 0 < n) (due : b.root.due ≤ t) (leaf : b.rest = [])
    (idle : Quiet (t+1) rest) (pos : 0 < total p b.main.xs) :
    let w := total p b.main.xs
    let k := (span t n rest-1)/w
    meter p t (b::rest) n =
      if 0 < k then 1 + meter p (t+k*w) (single b.main.xs w (t+k*w)::rest) (n-k*w)
      else 1 + meter p (t+1) (execute t p [] (b::rest)) (n-1) := by
  have no : ¬ 0 < span t n (b::rest) :=
    Nat.not_lt_of_ge (Nat.le_of_eq (span_zero (busy_head due)))
  have ready := And.intro due leaf
  have awake := (span_pos more).mpr idle
  rw [charge more]
  by_cases many : 0 < (span t n rest-1)/total p b.main.xs
  · simp only [choose,dif_neg no,turn,dif_pos ready,dif_pos awake,
      dif_neg (Nat.ne_of_gt pos),dif_pos many,if_pos many]
  · simp only [choose,dif_neg no,turn,dif_pos ready,dif_pos awake,
      dif_neg (Nat.ne_of_gt pos),dif_neg many,if_neg many,once]

theorem near_cost {t n : Nat} {p : Nat → Nat} {bs : List Bank}
    (more : 0 < n) (last : Near p t n bs) :
    meter p t bs n = 1 + meter p (t+1) (execute t p [] bs) (n-1) := by
  obtain ⟨b,rest,rfl,due,leaf,idle,small⟩ := last
  have positive := (span_pos more).mpr idle
  have pos : 0 < total p b.main.xs := by omega
  have none : (span t n rest-1)/total p b.main.xs = 0 := Nat.div_eq_of_lt (by omega)
  rw [renewal_cost more due leaf idle pos]
  simp only [none,Nat.lt_irrefl,if_false]

structure Bound (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) : Prop where
  hard : Critical t bs → meter p t bs n ≤ 7*rank bs+1
  collision : Clash t n bs → meter p t bs n ≤ 7*rank bs+2
  close : Near p t n bs → meter p t bs n ≤ 7*rank bs+3
  ready : Front t bs → ¬ Quiet (t+1) bs → meter p t bs n ≤ 7*rank bs+4
  known : Front t bs → meter p t bs n ≤ 7*rank bs+5
  busy : ¬ Quiet (t+1) bs → meter p t bs n ≤ 7*rank bs+6
  any : meter p t bs n ≤ 7*rank bs+7


theorem all_bounds (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :
    Bound p t bs n := by
  induction n using Nat.strongRecOn generalizing t bs with
  | ind n ih =>
    by_cases more : 0 < n
    · have next : ∀ t' bs', Bound p t' bs' (n-1) := ih (n-1) (by omega)
      have drop : rank (execute t p [] bs) < rank bs →
          meter p (t+1) (execute t p [] bs) (n-1) ≤ 7*rank bs := by
        intro strict
        have h := (next (t+1) (execute t p [] bs)).any
        omega
      have force : Critical t bs → meter p t bs n ≤ 7*rank bs+1 := by
        intro hard
        obtain ⟨busy,normal⟩ := critical_event hard
        rw [event_cost p more busy normal]
        have := drop (critical_rank p hard)
        omega
      have cap := span_le t n bs
      have finish : span t n bs = n → meter p t bs n = 1+7*rank bs := by
        intro full
        have sl := (span_pos more).mp (show 0 < span t n bs by omega)
        rw [gap_cost p more sl,full,Nat.sub_self,terminal]
      have wait : 0 < span t n bs → Bound p (t+span t n bs) bs (n-span t n bs) :=
        fun pos => ih _ (by omega) _ _
      have crash : Clash t n bs → meter p t bs n ≤ 7*rank bs+2 := by
        rintro (full|hard)
        · rw [finish full]
          omega
        · by_cases sl : Quiet (t+1) bs
          · rw [gap_cost p more sl]
            have := (wait ((span_pos more).mpr sl)).hard hard
            omega
          · rw [span_zero sl,Nat.add_zero] at hard
            have := force hard
            omega
      have close : Near p t n bs → meter p t bs n ≤ 7*rank bs+3 := by
        intro last
        rw [near_cost more last]
        by_cases falls : rank (execute t p [] bs) < rank bs
        · have := drop falls
          omega
        · have h := (next (t+1) (execute t p [] bs)).collision
            (near_clash more last (Nat.le_of_not_gt falls))
          have low : rank (execute t p [] bs) ≤ rank bs := by
            apply busy_rank
            obtain ⟨b,r,rfl,due,_⟩ := last
            exact busy_head due
          omega
      have pivot : Pivot t bs → meter p t bs n ≤ 7*rank bs+4 := by
        rintro ⟨b,rest,rfl,due,leaf,idle⟩
        have activity := (span_pos more).mpr idle
        have stop := span_le t n rest
        have smaller : n-span t n rest < n := by omega
        have count : rank (b::rest) = 2+rank rest := by
          rw [rank_cons,leaf,List.length_nil]
        by_cases free : total p b.main.xs = 0
        · rw [archive_cost more due leaf idle free]
          have restBound := ih (n-span t n rest) smaller (t+span t n rest)
            (archive (t+span t n rest) b.main.xs rest)
          by_cases void : b.main.xs = []
          · rw [archive,if_pos void] at restBound ⊢
            have := restBound.any
            omega
          · have fee : rank (archive (t+span t n rest) b.main.xs rest) = 2+rank rest := by
              rw [archive,if_neg void,rank_cons]
              rfl
            by_cases done : span t n rest = n
            · rw [show n-span t n rest = 0 by omega,terminal]
              omega
            · have := restBound.hard (archive_critical void (by omega))
              omega
        · let w := total p b.main.xs
          let d := span t n rest
          let k := (d-1)/w
          have pos : 0 < w := Nat.pos_of_ne_zero free
          by_cases short : d ≤ w
          · have := close ⟨b,rest,rfl,due,leaf,idle,short⟩
            omega
          · have many : 0 < k :=
              (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul]; omega)
            have done : k*w ≤ d-1 := Nat.div_mul_le_self _ _
            have positive := Nat.mul_pos many pos
            have within : n-k*w < n := by unfold d at done; omega
            have tail := (ih (n-k*w) within (t+k*w) (single b.main.xs w (t+k*w)::rest)).close
              (rotations_near (p:=p) (xs:=b.main.xs) rfl pos activity)
            rw [rank_cons] at tail
            change meter p (t+k*w) (single b.main.xs w (t+k*w)::rest) (n-k*w) ≤
              7*(0+2+rank rest)+3 at tail
            rw [renewal_cost more due leaf idle pos,if_pos many]
            change 1+meter p (t+k*w) (single b.main.xs w (t+k*w)::rest) (n-k*w) ≤ _
            omega
      have head : Front t bs → ¬ Quiet (t+1) bs → meter p t bs n ≤ 7*rank bs+4 := by
        intro front busy
        rcases front_cases front busy with hard|special
        · have := force hard
          omega
        · exact pivot special
      have known : Front t bs → meter p t bs n ≤ 7*rank bs+5 := by
        intro front
        by_cases sl : Quiet (t+1) bs
        · by_cases done : span t n bs = n
          · rw [finish done]
            omega
          · have := (wait ((span_pos more).mpr sl)).ready
              (front_later front (by omega)) (span_ends (by omega))
            rw [gap_cost p more sl]
            omega
        · have := head front sl
          omega
      have busy : ¬ Quiet (t+1) bs → meter p t bs n ≤ 7*rank bs+6 := by
        intro active
        by_cases special : Pivot t bs
        · have := pivot special
          omega
        · rw [event_cost p more active special]
          by_cases strict : rank (execute t p [] bs) < rank bs
          · have := drop strict
            omega
          · have h := (next (t+1) (execute t p [] bs)).known
              (busy_front active (Nat.le_of_not_gt strict))
            have := busy_rank p active
            omega
      refine ⟨force,crash,close,head,known,busy,?_⟩
      by_cases sl : Quiet (t+1) bs
      · by_cases done : span t n bs = n
        · rw [finish done]
          omega
        · have := (wait ((span_pos more).mpr sl)).busy (span_ends (by omega))
          rw [gap_cost p more sl]
          omega
      · have := busy sl
        omega
    · have eq : n = 0 := by omega
      subst n
      constructor <;> intros <;> rw [terminal] <;> omega

theorem jumps_bound (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :
    jumps p t bs n + 7*rank (fast p t bs n) ≤ 7*rank bs+7 := (all_bounds p t bs n).any

#print axioms jumps_bound
end Ticket.Machine.Jump

