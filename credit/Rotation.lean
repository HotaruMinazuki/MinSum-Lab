import Live

/-! Skipping inactive ticks and isolated renewals, exactly. These lemmas
are valid even on noncanonical bank states: no order invariant or distinct
deadline assumption is used. -/
namespace Ticket.Machine.Jump
open Scale

def blankRun (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :=
  finish (fun _ => p) (fun _ => []) t bs n

theorem blank_add (p : Nat → Nat) (t : Nat) (bs : List Bank) (n r : Nat) :
    blankRun p t bs (n+r) = blankRun p (t+n) (blankRun p t bs n) r :=
  finish_add _ _ _ _ _ _

theorem weaken {u v : Nat} {bs : List Bank} (q : Quiet v bs) (le : u ≤ v) :
    Quiet u bs := by
  intro b hb
  obtain ⟨root,rest⟩ := q b hb
  exact ⟨Nat.le_trans le root,fun f hf => Nat.le_trans le (rest f hf)⟩

theorem asleep {u n : Nat} {bs : List Bank} (p : Nat → Nat) (q : Quiet (u+n) bs) :
    blankRun p u bs n = bs :=
  quiet_finish (p:=fun _ => p) (ins:=fun _ => []) (xs:=[]) q
    (fun _ _ _ => ⟨rfl,rfl⟩)

def earliest (cap : Nat) : List Chunk → Nat
  | [] => cap
  | f::fs => min f.due (earliest cap fs)

def span (t n : Nat) (bs : List Bank) := earliest (t+n) (files bs)-t

theorem earliest_le (cap : Nat) (fs : List Chunk) : earliest cap fs ≤ cap := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih => rw [earliest]; omega

theorem earliest_due {f : Chunk} {fs : List Chunk} (cap : Nat) (mem : f ∈ fs) :
    earliest cap fs ≤ f.due := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    rw [earliest]
    rcases List.mem_cons.mp mem with rfl|hx
    · omega
    · have := ih hx
      omega

theorem span_le (t n : Nat) (bs : List Bank) : span t n bs ≤ n := by
  have := earliest_le (t+n) (files bs)
  unfold span
  omega

theorem span_quiet {t n : Nat} {bs : List Bank} (pos : 0 < span t n bs) :
    Quiet (t+span t n bs) bs := by
  intro b hb
  have low : t + span t n bs ≤ earliest (t+n) (files bs) := by
    unfold span at *
    omega
  constructor
  · have mem : b.main ∈ files bs := List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_self⟩
    exact Nat.le_trans low (earliest_due (f:=b.main) _ mem)
  · intro f hf
    have mem : f ∈ files bs := List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_of_mem _ hf⟩
    exact Nat.le_trans low (earliest_due _ mem)

def single (xs : IDs) (w t : Nat) : Bank := ⟨⟨xs,w,t⟩,collect [],[]⟩

theorem single_ids (xs : IDs) (w t : Nat) : (single xs w t).main.xs = xs := by
  simp [single,Bank.main,collect]

theorem isolated {t : Nat} {b : Bank} {rest : List Bank}
    (due : b.root.due ≤ t) (alone : b.rest = []) (quiet : Quiet (t+1) rest) :
    takeAll t [] (b::rest) = ⟨b.main.xs,b.main.mass,[],0,t,[],rest⟩ := by
  rw [takeAll,Harvest.wake,if_pos due,quiet_take quiet (Nat.lt_succ_self _)]
  simp [Bank.files,alone,Harvest.plus,mass]

theorem no_adoption {t : Nat} {rest : List Bank} (q : Quiet (t+1) rest) :
    takeIn t rest = [] ∧ leave t rest = rest := by
  induction rest with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have due := (q b (by simp)).1
    have no : early t b = false := by simp [early,show ¬ b.root.due ≤ t by omega]
    obtain ⟨empty,same⟩ := ih (fun c hc => q c (List.mem_cons_of_mem _ hc))
    unfold takeIn leave at *
    simp [no,empty,same]

theorem one_renewal {t w : Nat} {p : Nat → Nat} {b : Bank} {rest : List Bank}
    (due : b.root.due ≤ t) (alone : b.rest = []) (weight : total p b.main.xs = w)
    (pos : 0 < w) (quiet : Quiet (t+w+1) rest) :
    execute t p [] (b::rest) = single b.main.xs w (t+w) :: rest := by
  obtain ⟨take,leave⟩ := no_adoption quiet
  have asleepNow : Quiet (t+1) rest := weaken quiet (by omega)
  rw [execute,isolated due alone asleepNow]
  simp [Harvest.output,Harvest.root,Harvest.finish,Harvest.limit,Harvest.weight,
    weight,Nat.ne_of_gt pos,assemble,take,leave,ranked,pack,single]

theorem one_period {t w : Nat} {p : Nat → Nat} {b : Bank} {rest : List Bank}
    (due : b.root.due ≤ t) (alone : b.rest = []) (weight : total p b.main.xs = w)
    (pos : 0 < w) (quiet : Quiet (t+w+1) rest) :
    blankRun p t (b::rest) w = single b.main.xs w (t+w) :: rest := by
  cases w with
  | zero => contradiction
  | succ v =>
    have first := one_renewal due alone weight pos quiet
    rw [blankRun,finish,first]
    apply asleep
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · simp [single]
      omega
    · exact weaken quiet (show t+1+v ≤ t+v.succ+1 by omega) _ h

theorem rotations {t w count : Nat} {p : Nat → Nat} {b : Bank} {rest : List Bank}
    (due : b.root.due ≤ t) (alone : b.rest = []) (weight : total p b.main.xs = w)
    (pos : 0 < w) (many : 0 < count) (quiet : Quiet (t+count*w+1) rest) :
    blankRun p t (b::rest) (count*w) = single b.main.xs w (t+count*w) :: rest := by
  induction count with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_mul] at quiet ⊢
    by_cases none : n = 0
    · subst n
      simp only [Nat.zero_mul,Nat.zero_add] at quiet ⊢
      exact one_period due alone weight pos quiet
    · have first := ih (Nat.pos_of_ne_zero none) (weaken quiet (by omega))
      rw [blank_add,first,← Nat.add_assoc]
      have second := one_period (b:=single b.main.xs w (t+n*w)) (t:=t+n*w)
        (p:=p) (w:=w) (Nat.le_refl _) rfl (by rw [single_ids]; exact weight)
        pos (weaken quiet (by omega))
      rw [single_ids] at second
      exact second

theorem archive_run {t n : Nat} {p : Nat → Nat} {b : Bank} {rest : List Bank}
    (due : b.root.due ≤ t) (alone : b.rest = []) (zero : total p b.main.xs = 0)
    (many : 0 < n) (quiet : Quiet (t+n) rest) :
    blankRun p t (b::rest) n = archive (t+n) b.main.xs rest := by
  cases n with
  | zero => contradiction
  | succ n =>
    have first : execute t p [] (b::rest) = archive (t+1) b.main.xs rest := by
      rw [execute,isolated due alone (weaken quiet (by omega))]
      simp [Harvest.output,Harvest.root,Harvest.finish,Harvest.limit,Harvest.weight,
        zero,assemble,archive]
    have eq : t+n.succ = t+1+n := by omega
    rw [eq] at quiet
    rw [blankRun,finish,first,eq]
    exact quiet_finish quiet (fun _ _ _ => ⟨rfl,zero⟩)

end Ticket.Machine.Jump

