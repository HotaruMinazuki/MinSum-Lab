import Assembly

namespace Ticket.Machine

/-- A nonzero carry comes from an actual, still-running main file. -/
def Backed (t : Nat) (a : Harvest) :=
  0 < a.carry → t < a.start ∧ a.held ≠ []

theorem wake_backed {m : Model} {s : Clocks} {t : Nat} {b : Bank}
    (ok : Fit m s t b) : Backed t (Harvest.wake t b) := by
  rw [Harvest.wake]
  split
  · simp [Backed]
  next future =>
    split
    · simp [Backed]
    · exact fun _ => ⟨Nat.lt_of_not_ge future,ok.real⟩

theorem Backed.plus {t : Nat} {a b : Harvest} (x : Backed t a) (y : Backed t b) :
    Backed t (a.plus b) := by
  intro pos
  change 0 < a.carry+b.carry at pos
  by_cases l : 0 < a.carry
  · obtain ⟨u,v⟩ := x l
    exact ⟨Nat.lt_of_lt_of_le u (Nat.le_max_left _ _),by simp [Harvest.plus,v]⟩
  · obtain ⟨u,v⟩ := y (by omega)
    exact ⟨Nat.lt_of_lt_of_le u (Nat.le_max_right _ _),by simp [Harvest.plus,v]⟩

theorem take_backed {m : Model} {s : Clocks} {t : Nat} {fresh : IDs} {bs : List Bank}
    (ok : ∀ b ∈ bs, Fit m s t b) : Backed t (takeAll t fresh bs) := by
  induction bs with
  | nil => simp [takeAll,Backed]
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    exact (wake_backed first).plus (ih rest)

theorem Plan.start_le {m : Model} {s : Clocks} {t : Nat} {a : Harvest}
    (pa : Plan m s t a) (p : Nat → Nat) : a.start ≤ a.finish p t := by
  unfold Harvest.finish
  split
  next z =>
    unfold Harvest.limit at z
    have low := (pa.none (by omega)).1
    omega
  next => omega

theorem Plan.forward {m : Model} {s : Clocks} {t : Nat} {a : Harvest}
    (pa : Plan m s t a) (w : Backed t a) (p : Nat → Nat) :
    t < a.finish p t := by
  unfold Harvest.finish
  split
  · omega
  next pos =>
    have lo := pa.time
    by_cases z : a.carry = 0
    · unfold Harvest.limit at pos
      omega
    · have late := (w (Nat.pos_of_ne_zero z)).1
      omega

theorem Plan.zero_pool {m : Model} {s : Clocks} {t : Nat} {a : Harvest}
    (pa : Plan m s t a) {p : Nat → Nat} (z : a.limit p = 0) :
    a.finish p t = t+1 ∧ a.pool = [] := by
  refine ⟨by simp [Harvest.finish,z],List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro f hf
  obtain ⟨_,_,gt,le⟩ := pa.offered f hf
  unfold Harvest.limit at z
  have eq := (pa.none (by omega)).1
  omega

theorem Backed.nonempty {t : Nat} {a : Harvest}
    (w : Backed t a) {p : Nat → Nat} (pos : 0 < a.limit p) :
    a.stacked ≠ [] := by
  intro eq
  obtain ⟨x,y⟩ := List.append_eq_nil_iff.mp eq
  by_cases z : a.carry = 0
  · simp [Harvest.limit,Harvest.weight,x,z] at pos
  · exact (w (Nat.pos_of_ne_zero z)).2 y

/-- Clock facts required for transferring both adopted and untouched chunks. -/
structure Update (s s' : Clocks) (a : Harvest) (d : Nat) : Prop where
  renew : ∀ x, s'.release x ≤ max (s.release x) d
  others : ∀ x, x ∉ a.out → s'.release x ≤ s.release x
  barrier : ∀ x, s'.fence x ≤ max (s.fence x) d

theorem event_update (m : Model) (s : Clocks) (a : Harvest) (e : Event)
    (member : ∀ l ∈ e.marks, l.x ∈ a.out) :
    Update s (e.next m s) a e.due := by
  constructor
  · intro x
    simp only [Event.next]
    split <;> omega
  · intro x outside
    have neg : ¬e.marks.any (fun l => !l.zero && l.x == x) = true := by
      intro bad
      obtain ⟨l,h,eq⟩ := List.any_eq_true.mp bad
      have lx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).2
      exact outside (lx ▸ member l h)
    simp only [Event.next,if_neg neg]
    omega
  · intro x
    simp only [Event.next]
    split <;> omega

theorem Plan.new_root {m : Model} {s z : Clocks} {t : Nat} {a : Harvest}
    (pa : Plan m s t a) (upd : Update s z a (a.finish (m.price t) t)) :
    Held m z t (a.finish (m.price t) t) (a.root (m.price t) t) := by
  have endOk := pa.start_le (m.price t)
  have begin := pa.time
  constructor
  · intro x mem
    have rel := upd.renew x
    have fen := upd.barrier x
    change m.born x ≤ t ∧ z.release x ≤ a.finish (m.price t) t ∧
            z.fence x ≤ a.finish (m.price t) t
    rcases List.mem_append.mp mem with out|held
    · obtain ⟨birth,limit,guard⟩ := pa.available x out
      omega
    · obtain ⟨birth,limit,guard⟩ := pa.reserved.safe x held
      change s.release x ≤ a.start at limit
      omega
  · intro u le stop
    have hlo := price_later (m:=m) (t:=t) (xs:=a.out)
      (fun x h => (pa.available x h).1) le stop
    have hhi := pa.reserved.worth u le stop
    rw [Harvest.root, total_join]
    exact Nat.add_le_add hlo hhi

theorem Held.retained {m : Model} {s z : Clocks} {t barrier d newB : Nat}
    {a : Harvest} {f : Chunk} (h : Held m s t barrier f)
    (u : Update s z a d) (bd : barrier ≤ newB) (nd : d ≤ newB)
    (sep : ∀ x ∈ f.xs, x ∉ a.out) : Held m z t newB f := by
  refine ⟨?_,h.worth⟩
  intro x hx
  obtain ⟨born,old,fence⟩ := h.safe x hx
  have release := u.others x (sep x hx)
  have guard := u.barrier x
  omega

def Unique (a : Harvest) :=
  ∀ x, a.stacked.count x + (contents a.saved).count x ≤ 1

theorem Unique.unmarked {a : Harvest} (h : Unique a) {f : Chunk}
    (mem : f ∈ a.saved) : ∀ x ∈ f.xs, x ∉ a.out := by
  intro x hx hx'
  have left := tagged hx'
  have right := tagged (contents_mem mem hx)
  have one := h x
  rw [Harvest.stacked,List.count_append] at one
  omega

theorem Unique.in_bank {a : Harvest} (h : Unique a) {b : Bank}
    (mem : b ∈ a.idle) {f : Chunk} (hf : f ∈ b.files) :
    ∀ x ∈ f.xs, x ∉ a.out :=
  h.unmarked (List.mem_append_right a.pool (List.mem_flatMap.mpr ⟨b,mem,hf⟩))

theorem Plan.saved_bank {m : Model} {s z : Clocks} {t d : Nat} {a : Harvest}
    (pa : Plan m s t a) (u : Update s z a d) (nd : Unique a)
    {b : Bank} (mem : b ∈ a.idle) (lb : d ≤ b.root.due) :
    Fit m z (t+1) b := by
  obtain ⟨fit,late,ext⟩ := pa.asleep b mem
  have main := nd.in_bank mem (f:=b.main) (by simp [Bank.files])
  refine ⟨fit.real,late,fun h => Nat.le_trans (fit.zero h) (Nat.le_succ _),
      ?_,?_,fit.headDue,?_,fit.cross⟩
  · exact (fit.base.retained u (Nat.le_refl _) lb
      (fun x hx => main x (List.mem_append_left _ hx))).succ
  · exact (fit.head.retained u (Nat.le_refl _) lb
      (fun x hx => main x (List.mem_append_right _ hx))).succ
  · intro f hf
    obtain ⟨h,n,lo,hi,_⟩ := fit.ext f hf
    exact ⟨(h.retained u (Nat.le_refl _) lb
      (nd.in_bank mem (List.mem_cons_of_mem _ hf))).succ,n,lo,hi,ext f hf⟩

theorem Plan.supplied {m : Model} {s z : Clocks} {t d : Nat} {a : Harvest}
    (pa : Plan m s t a) (u : Update s z a d) (nd : Unique a)
    (st : a.start ≤ d) :
    ∀ f ∈ a.pool ++ files (takeIn d a.idle), Offer m z t d f := by
  intro f hf
  rcases List.mem_append.mp hf with here|there
  · obtain ⟨h,n,lo,hi⟩ := pa.offered f here
    exact ⟨h.retained u st (Nat.le_refl _) (nd.unmarked
      (List.mem_append_left _ here)),n,lo,Nat.le_trans hi st⟩
  · obtain ⟨b,hb,inb⟩ := List.mem_flatMap.mp there
    obtain ⟨idle,cap⟩ := adopted.mp hb
    obtain ⟨fit,future,live⟩ := pa.asleep b idle
    obtain ⟨h,n,hi,_⟩ := fit.all f inb
    refine ⟨h.retained u cap (Nat.le_refl _) (nd.in_bank idle inb),
       n,?_,Nat.le_trans hi cap⟩
    rcases List.mem_cons.mp inb with rfl|out
    · exact future
    · exact live f out

theorem Plan.assembled {m : Model} {s z : Clocks} {t : Nat} {a : Harvest}
    (pa : Plan m s t a) (back : Backed t a) (stop : t < m.horizon)
    (u : Update s z a (a.finish (m.price t) t)) (nd : Unique a) :
    Credited m z t (a.root (m.price t) t) a.saved (a.output (m.price t) t) :=
  assemble_safe stop (pa.forward back _) (fun h => pa.zero_pool h)
    (fun h => back.nonempty h) (pa.new_root u)
    (fun b h => (pa.asleep b h).2.1)
    (fun _ h le => pa.saved_bank u nd h le)
    (fun _ => pa.supplied u nd (pa.start_le _))

end Ticket.Machine
