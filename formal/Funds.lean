import Order

namespace Ticket.Machine

/-- All nonzero harvest records are supplied either by a real incoming batch
or by one or more fully charged files. Empty inputs remain inexpensive. -/
def ticket (xs : IDs) := if xs = [] then 0 else 1

def Harvest.saved (a : Harvest) := a.pool ++ files a.idle
def Harvest.stacked (a : Harvest) := a.out ++ a.held
def Harvest.reserve (a : Harvest) : Chunk := ⟨a.held,a.carry,a.start⟩

structure Plan (m : Model) (s : Clocks) (t : Nat) (a : Harvest) : Prop where
  time : t ≤ a.start
  available : ∀ x ∈ a.out, m.born x ≤ t ∧ s.release x ≤ t ∧ s.fence x ≤ a.start
  reserved : Held m s t a.start a.reserve
  inheritance : a.carry ≤ a.old
  none : a.carry = 0 → a.start = t ∧ a.held = []
  offered : ∀ f ∈ a.pool, Held m s t a.start f ∧ f.xs ≠ [] ∧ t < f.due ∧ f.due ≤ a.start
  asleep : ∀ b ∈ a.idle, Fit m s t b ∧ t < b.root.due ∧ ∀ f ∈ b.rest, t < f.due

structure Funds (t : Nat) (fresh : IDs) (fs : List Chunk) (a : Harvest) : Prop where
  ids : ∀ x, a.stacked.count x + (contents a.saved).count x =
         fresh.count x + (contents fs).count x
  nominal : a.old + a.carry + mass a.saved = mass fs
  time : (a.start-t) + debt t a.saved ≤ debt t fs
  count : ticket a.stacked + a.saved.length ≤ ticket fresh + fs.length
  origin : ∀ f ∈ a.saved, f ∈ fs

theorem plan_mature {m : Model} {s : Clocks} {t : Nat} {b : Bank}
    (fit : Fit m s t b) (done : b.root.due ≤ t) :
    Plan m s t (Harvest.wake t b) := by
  rw [Harvest.wake,if_pos done]
  refine ⟨Nat.le_refl _,?_,empty_held m s t t t,by simp,by simp,by simp,by simp⟩
  intro x hx
  obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨ok,_,cap,_⟩ := fit.all f hf
  obtain ⟨a,c,d⟩ := ok.safe x mem
  exact ⟨a,Nat.le_trans c (Nat.le_trans cap done),Nat.le_trans d done⟩

theorem plan_rest {m : Model} {s : Clocks} {t : Nat} {b : Bank}
    (fit : Fit m s t b) (wait : ¬b.root.due ≤ t) (no : mature t b.rest = []) :
    Plan m s t (Harvest.wake t b) := by
  rw [Harvest.wake,if_neg wait,if_pos no]
  refine ⟨Nat.le_refl _,by simp,empty_held m s t t t,by simp,by simp,by simp,?_⟩
  intro p hp
  have eq : p = b := List.mem_singleton.mp hp
  subst p
  refine ⟨fit,Nat.lt_of_not_ge wait,?_⟩
  intro f hf
  apply Nat.lt_of_not_ge
  intro notLate
  have earlyFile : f ∈ mature t b.rest := matured.mpr ⟨hf,by omega⟩
  rw [no] at earlyFile
  contradiction

theorem plan_forced {m : Model} {s : Clocks} {t : Nat} {b : Bank}
    (fit : Fit m s t b) (wait : ¬b.root.due ≤ t) (yes : mature t b.rest ≠ []) :
    Plan m s t (Harvest.wake t b) := by
  rw [Harvest.wake,if_neg wait,if_neg yes]
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ yes
  obtain ⟨mem,due⟩ := matured.mp hf
  have prefixEnd := Nat.le_trans (fit.ext f mem).2.2.1 due
  refine ⟨Nat.le_of_lt (Nat.lt_of_not_ge wait),?_,fit.base,?_,?_,?_,by simp⟩
  · intro x hx
    rcases List.mem_append.mp hx with pre|someFile
    · obtain ⟨a,c,d⟩ := fit.head.safe x pre
      exact ⟨a,Nat.le_trans c prefixEnd,d⟩
    · obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp someFile
      obtain ⟨inRest,time⟩ := matured.mp hg
      obtain ⟨a,c,d⟩ := (fit.ext g inRest).1.safe x inside
      exact ⟨a,Nat.le_trans c time,d⟩
  · obtain ⟨g,hg,before,amt⟩ := fit.cross f mem
    have got : g ∈ mature t b.rest := matured.mpr ⟨hg,Nat.le_trans before due⟩
    exact Nat.le_trans amt (Nat.add_le_add_left (total_mem Chunk.mass got) _)
  · intro eq
    exact False.elim (wait (fit.zero eq))
  · intro g hg
    obtain ⟨inside,gt⟩ := future.mp hg
    obtain ⟨ok,full,_,cap,_⟩ := fit.ext g inside
    exact ⟨ok,full,gt,cap⟩

theorem wake_plan {m : Model} {s : Clocks} {t : Nat} {b : Bank}
    (fit : Fit m s t b) : Plan m s t (Harvest.wake t b) := by
  by_cases done : b.root.due ≤ t
  · exact plan_mature fit done
  by_cases no : mature t b.rest = []
  · exact plan_rest fit done no
  exact plan_forced fit done no

theorem wake_funds (t : Nat) (b : Bank) :
    Funds t [] b.files (Harvest.wake t b) := by
  rw [Harvest.wake]
  split
  · constructor
    · intro x; simp [Harvest.stacked,Harvest.saved,Bank.files]
    · simp [Harvest.saved,mass]
    · simp [Harvest.saved,debt]
    · simp [Harvest.stacked,Harvest.saved,Bank.files,ticket]; split <;> omega
    · simp [Harvest.saved]
  split
  · constructor
    · intro x; simp [Harvest.stacked,Harvest.saved,Bank.files]
    · simp [Harvest.saved,mass,Bank.files]
    · simp [Harvest.saved,debt,Bank.files]
    · simp [Harvest.stacked,Harvest.saved,Bank.files,ticket]
    · simp [Harvest.saved,Bank.files]
  have partition := maturity_perm t b.rest
  constructor
  · intro x
    have eq := count_facts partition x
    simp only [contents_add,List.count_append] at eq
    simp [Harvest.stacked,Harvest.saved,Bank.files,Bank.main]
    omega
  · have eq := total_perm Chunk.mass partition
    rw [total_join] at eq
    simp [Harvest.saved,Bank.files,Bank.main,mass]
    omega
  · have eq := total_perm (gap t) partition
    rw [total_join] at eq
    simp only [Harvest.saved,Bank.files,Bank.main,debt,files_nil,List.append_nil,
      total_cons,gap] at *
    omega
  · have len := List.length_filter_le (fun f => !ripe t f) b.rest
    simp [Harvest.saved,Harvest.stacked,later,ticket,Bank.files]
    split <;> omega
  · intro f hf
    simp only [Harvest.saved,files_nil,List.append_nil] at hf
    exact List.mem_cons_of_mem _ (future.mp hf).1

theorem Plan.plus {m : Model} {s : Clocks} {t : Nat} {a b : Harvest}
    (pa : Plan m s t a) (pb : Plan m s t b) : Plan m s t (a.plus b) := by
  let z := max a.start b.start
  have left : a.start ≤ z := Nat.le_max_left _ _
  have right : b.start ≤ z := Nat.le_max_right _ _
  refine ⟨Nat.le_trans pa.time left,?_,?_,Nat.add_le_add pa.inheritance pb.inheritance,
    ?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with u|v
    · obtain ⟨a,c,d⟩ := pa.available x u
      exact ⟨a,c,Nat.le_trans d left⟩
    · obtain ⟨a,c,d⟩ := pb.available x v
      exact ⟨a,c,Nat.le_trans d right⟩
  · exact (pa.reserved.raise left).add (pb.reserved.raise right) left right
  · intro zero
    change a.carry+b.carry = 0 at zero
    obtain ⟨ha,ua⟩ := pa.none (by omega)
    obtain ⟨hb,ub⟩ := pb.none (by omega)
    simp [Harvest.plus,ha,hb,ua,ub]
  · intro f hf
    rcases List.mem_append.mp hf with u|v
    · obtain ⟨ok,n,lo,hi⟩ := pa.offered f u
      exact ⟨ok.raise left,n,lo,Nat.le_trans hi left⟩
    · obtain ⟨ok,n,lo,hi⟩ := pb.offered f v
      exact ⟨ok.raise right,n,lo,Nat.le_trans hi right⟩
  · intro q hq
    exact (List.mem_append.mp hq).elim (pa.asleep q) (pb.asleep q)

theorem ticket_plus (a b : Harvest) :
    ticket (a.plus b).stacked ≤ ticket a.stacked + ticket b.stacked := by
  by_cases h : a.out = [] ∧ a.held = []
  · simp [Harvest.plus,Harvest.stacked,ticket,h.1,h.2]
  have ha : ticket a.stacked = 1 := by simp [ticket,Harvest.stacked,h]
  rw [ha]
  unfold ticket
  split <;> omega

theorem saved_perm (a b : Harvest) :
    (a.plus b).saved.Perm (a.saved ++ b.saved) := by
  simp only [Harvest.plus,Harvest.saved,files_add,List.append_assoc]
  apply List.Perm.append_left
  have swap : (b.pool ++ files a.idle).Perm (files a.idle ++ b.pool) :=
    List.perm_append_comm
  simpa only [List.append_assoc] using swap.append_right (files b.idle)

theorem Funds.plus {t : Nat} {fresh : IDs} {fs gs : List Chunk} {a b : Harvest}
    (fa : Funds t [] fs a) (fb : Funds t fresh gs b) :
    Funds t fresh (fs ++ gs) (a.plus b) := by
  have perm := saved_perm a b
  constructor
  · intro x
    rw [count_facts perm]
    have l := fa.ids x
    have r := fb.ids x
    simp only [Harvest.stacked,Harvest.plus,contents_add,List.count_append,List.count_nil]
      at l r ⊢
    omega
  · rw [mass,total_perm _ perm,total_join]
    have l := fa.nominal
    have r := fb.nominal
    simp only [mass,Harvest.plus,total_join] at *
    omega
  · have l := fa.time
    have r := fb.time
    rw [debt,total_perm _ perm,total_join]
    simp only [debt,Harvest.plus,total_join] at *
    omega
  · have l := fa.count
    have r := fb.count
    have sub := ticket_plus a b
    have empty : ticket [] = 0 := rfl
    rw [perm.length_eq,List.length_append,List.length_append]
    omega
  · intro f hf
    rcases List.mem_append.mp (perm.mem_iff.mp hf) with u|v
    · exact List.mem_append_left _ (fa.origin f u)
    · exact List.mem_append_right _ (fb.origin f v)

theorem take_plan {m : Model} {s : Clocks} {t : Nat} {fresh : IDs} {bs : List Bank}
    (ok : ∀ b ∈ bs, Fit m s t b)
    (birth : ∀ x ∈ fresh, m.born x ≤ t ∧ s.release x ≤ t ∧ s.fence x ≤ t) :
    Plan m s t (takeAll t fresh bs) := by
  induction bs with
  | nil =>
    exact ⟨Nat.le_refl _,birth,empty_held m s t t t,Nat.le_refl _,
      fun _ => ⟨rfl,rfl⟩,by simp [takeAll],by simp [takeAll]⟩
  | cons b bs ih =>
    obtain ⟨first,other⟩ := List.forall_mem_cons.mp ok
    exact (wake_plan first).plus (ih other)

theorem take_funds (t : Nat) (fresh : IDs) (bs : List Bank) :
    Funds t fresh (files bs) (takeAll t fresh bs) := by
  induction bs with
  | nil =>
    constructor <;> simp [takeAll,Harvest.stacked,Harvest.saved,mass,debt]
  | cons b bs ih => exact (wake_funds t b).plus ih

end Ticket.Machine
