import Funds

/-! Unit charge construction for the marked expenditure of one harvest.
The controller issues marks independently of the end of the input.
Each row has its own consecutive block of ticks and every unit height
of an issued version has exactly one timestamp. -/
namespace Ticket.Machine

def unitBlock (x t start : Nat) : Nat → List Mark
  | 0 => []
  | n+1 => ⟨x,n,t,start+n,false⟩ :: unitBlock x t start n

def scheduleMarks (price : Nat → Nat) (t start : Nat) : IDs → List Mark
  | [] => []
  | x::xs => unitBlock x t start (price x) ++ scheduleMarks price t (start+price x) xs

def sentinel (t : Nat) : IDs → List Mark
  | [] => []
  | x::_ => [⟨x,0,t,t,true⟩]

def Harvest.labels (a : Harvest) (price : Nat → Nat) (t : Nat) : List Mark :=
  if a.limit price = 0 then sentinel t a.out
  else scheduleMarks price t a.start a.out

def Harvest.receiptEvent (a : Harvest) (price : Nat → Nat) (t extra written : Nat) :
    Event :=
  ⟨t,a.finish price t,a.labels price t,a.old,a.carry,extra,written⟩

theorem unitBlock_length (x t start v : Nat) :
    (unitBlock x t start v).length = v := by
  induction v <;> simp [unitBlock, *]

theorem unitBlock_spec {x t start v : Nat} {b : Mark}
    (h : b ∈ unitBlock x t start v) :
    b.x = x ∧ b.issued = t ∧ b.zero = false ∧
    b.height < v ∧ b.tick = start + b.height := by
  induction v with
  | zero => simp [unitBlock] at h
  | succ n ih =>
    rw [unitBlock] at h
    rcases List.mem_cons.mp h with rfl|later
    · simp
    · obtain ⟨row,issued,normal,cap,due⟩ := ih later
      exact ⟨row,issued,normal,by omega,due⟩

theorem unitBlock_full {x t start v h : Nat} (small : h < v) :
    (⟨x,h,t,start+h,false⟩ : Mark) ∈ unitBlock x t start v := by
  induction v with
  | zero => omega
  | succ n ih =>
    rw [unitBlock,List.mem_cons]
    by_cases same : h=n
    · left
      rw [same]
    · exact Or.inr (ih (by omega))

theorem unitBlock_pairs (x t start v : Nat) :
    (unitBlock x t start v).Pairwise Different := by
  induction v with
  | zero => simp [unitBlock]
  | succ n ih =>
    rw [unitBlock,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro b hb
    obtain ⟨_,_,_,low,slot⟩ := unitBlock_spec hb
    simp only [Different]
    omega

theorem schedule_length (price : Nat → Nat) (t start : Nat) (xs : IDs) :
    (scheduleMarks price t start xs).length = total price xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [scheduleMarks,List.length_append,unitBlock_length,ih,total_cons]

theorem schedule_spec {price : Nat → Nat} {t start : Nat} {xs : IDs} {b : Mark}
    (h : b ∈ scheduleMarks price t start xs) :
    b.x ∈ xs ∧ b.issued = t ∧ b.zero = false ∧
    b.height < price b.x ∧ start ≤ b.tick ∧ b.tick < start+total price xs := by
  induction xs generalizing start with
  | nil => simp [scheduleMarks] at h
  | cons x xs ih =>
    rw [scheduleMarks,List.mem_append] at h
    rw [total_cons]
    rcases h with first|later
    · obtain ⟨row,issued,normal,cap,slot⟩ := unitBlock_spec first
      rw [row]
      exact ⟨List.mem_cons_self,issued,normal,cap,by omega,by omega⟩
    · obtain ⟨row,issued,normal,cap,lo,hi⟩ := ih later
      exact ⟨List.mem_cons_of_mem _ row,issued,normal,cap,by omega,by omega⟩

theorem schedule_pairs (price : Nat → Nat) (t start : Nat) {xs : IDs}
    (unique : xs.Nodup) : (scheduleMarks price t start xs).Pairwise Different := by
  induction xs generalizing start with
  | nil => simp [scheduleMarks]
  | cons x xs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    rw [scheduleMarks,List.pairwise_append]
    refine ⟨unitBlock_pairs _ _ _ _,ih _ distinct,?_⟩
    intro b hb c hc
    obtain ⟨eq,_,_,upper,pos⟩ := unitBlock_spec hb
    obtain ⟨member,_,_,_,lower,_⟩ := schedule_spec hc
    refine ⟨by omega,?_⟩
    intro same
    have id : c.x = x := same.symm.trans eq
    exact False.elim (absent (id ▸ member))

theorem schedule_full {price : Nat → Nat} {t start u : Nat} {xs : IDs}
    (lo : start ≤ u) (hi : u < start+total price xs) :
    ∃ b ∈ scheduleMarks price t start xs, b.tick = u := by
  induction xs generalizing start with
  | nil => simp at hi; omega
  | cons x xs ih =>
    rw [total_cons] at hi
    rw [scheduleMarks]
    by_cases here : u < start + price x
    · have hit := unitBlock_full (x:=x) (t:=t) (start:=start)
        (show u-start < price x by omega)
      exact ⟨_,List.mem_append_left _ hit,show start+(u-start)=u by omega⟩
    · obtain ⟨b,hb,eq⟩ := ih (start:=start+price x) (by omega) (by omega)
      exact ⟨b,List.mem_append_right _ hb,eq⟩

theorem schedule_unit {price : Nat → Nat} {t start x height : Nat} {xs : IDs}
    (mem : x ∈ xs) (small : height < price x) :
    ∃ b ∈ scheduleMarks price t start xs, b.x = x ∧ b.height = height := by
  induction xs generalizing start with
  | nil => contradiction
  | cons y ys ih =>
    rw [scheduleMarks]
    rcases List.mem_cons.mp mem with rfl|later
    · have hit := unitBlock_full (x:=x) (t:=t) (start:=start) small
      exact ⟨_,List.mem_append_left _ hit,rfl,rfl⟩
    · obtain ⟨b,hb,eq,h⟩ := ih (start:=start+price y) later
      exact ⟨b,List.mem_append_right _ hb,eq,h⟩

theorem sentinel_length (t : Nat) (xs : IDs) :
    (sentinel t xs).length = ticket xs := by
  cases xs <;> simp [sentinel,ticket]

theorem sentinel_spec {t : Nat} {xs : IDs} {b : Mark} (h : b ∈ sentinel t xs) :
    b.x ∈ xs ∧ b.issued = t ∧ b.zero = true ∧ b.tick = t := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [sentinel,List.mem_singleton] at h
    subst b
    simp

theorem Harvest.label_out {a : Harvest} {price : Nat → Nat} {t : Nat} {b : Mark}
    (h : b ∈ a.labels price t) : b.x ∈ a.out := by
  unfold Harvest.labels at h
  split at h
  next => exact (sentinel_spec h).1
  next => exact (schedule_spec h).1

theorem Harvest.label_pairs (a : Harvest) (price : Nat → Nat) (t : Nat)
    (nd : a.stacked.Nodup) : (a.labels price t).Pairwise Different := by
  unfold Harvest.labels
  split
  · cases a.out <;> simp [sentinel]
  · have h := List.pairwise_append.mp nd
    exact schedule_pairs price t a.start h.1

theorem Harvest.receipt_size (a : Harvest) (price : Nat → Nat) (t extra written : Nat) :
    (a.receiptEvent price t extra written).size = a.weight price := by
  change ((a.labels price t).filter (fun b => !b.zero)).length = _
  rw [Harvest.labels]
  split
  next zero =>
    have w : a.weight price = 0 := by
      unfold Harvest.limit at zero
      omega
    rw [w]
    cases a.out <;> simp [sentinel]
  next =>
    have eq : (scheduleMarks price t a.start a.out).filter (fun b => !b.zero) =
        scheduleMarks price t a.start a.out := by
      apply List.filter_eq_self.mpr
      intro b hb
      simp [(schedule_spec hb).2.2.1]
    rw [eq]
    exact schedule_length _ _ _ _

theorem Harvest.receipt_length (a : Harvest) (price : Nat → Nat) (t extra written : Nat)
    (none : a.carry = 0 → a.held = []) :
    (a.receiptEvent price t extra written).marks.length =
    a.weight price + (if a.limit price = 0 then ticket a.stacked else 0) := by
  change (a.labels price t).length = _
  by_cases zero : a.limit price = 0
  · have z : a.weight price = 0 ∧ a.carry = 0 := by
      unfold Harvest.limit at zero
      omega
    simp only [Harvest.labels,zero,if_true,sentinel_length,z.1,Nat.zero_add,
      Harvest.stacked,none z.2,List.append_nil]
  · simp only [Harvest.labels,zero,if_false,Nat.add_zero,schedule_length,Harvest.weight]

theorem Harvest.label_time {a : Harvest} {price : Nat → Nat} {t : Nat} {b : Mark}
    (h : b ∈ a.labels price t) :
    b.issued = t ∧
    (b.zero = true → b.tick = t ∧ a.limit price = 0) ∧
    (b.zero = false → b.height < price b.x ∧
      a.start ≤ b.tick ∧ b.tick < a.finish price t) := by
  unfold Harvest.labels at h
  split at h
  next zero =>
    obtain ⟨_,issue,archive,tick⟩ := sentinel_spec h
    simp [issue,archive,tick,zero]
  next nonzero =>
    obtain ⟨_,issue,service,bound,lo,hi⟩ := schedule_spec h
    simp [issue,service,bound,lo,hi,Harvest.finish,nonzero,Harvest.weight]

theorem Harvest.service_ticks {a : Harvest} {price : Nat → Nat} {t u : Nat}
    (low : a.start ≤ u) (hi : u < a.start+a.weight price) :
    ∃ b ∈ a.labels price t, b.zero = false ∧ b.tick = u := by
  have nonzero : a.limit price ≠ 0 := by unfold Harvest.limit; omega
  rw [Harvest.labels,if_neg nonzero]
  obtain ⟨b,hb,time⟩ := schedule_full (t:=t) (price:=price) (xs:=a.out) low hi
  exact ⟨b,hb,(schedule_spec hb).2.2.1,time⟩

theorem Harvest.service_units {a : Harvest} {price : Nat → Nat} {t x h : Nat}
    (mem : x ∈ a.out) (height : h < price x) :
    ∃ b ∈ a.labels price t, b.zero = false ∧ b.x = x ∧ b.height = h := by
  have cap : price x ≤ a.weight price := total_mem price mem
  have nonzero : a.limit price ≠ 0 := by unfold Harvest.limit; omega
  rw [Harvest.labels,if_neg nonzero]
  obtain ⟨b,hb,info⟩ := schedule_unit (t:=t) (start:=a.start) mem height
  exact ⟨b,hb,(schedule_spec hb).2.2.1,info⟩

theorem Harvest.archive_tick {a : Harvest} {price : Nat → Nat} {t : Nat}
    (zero : a.limit price = 0) (has : a.out ≠ []) :
    ∃ b ∈ a.labels price t, b.zero = true ∧ b.tick = t := by
  rw [Harvest.labels,if_pos zero]
  cases eq : a.out with
  | nil => contradiction
  | cons x xs =>
    exact ⟨⟨x,0,t,t,true⟩,List.mem_singleton.mpr rfl,rfl,rfl⟩

theorem Harvest.label_ready {m : Model} {s : Clocks} {t : Nat} {a : Harvest}
    (plan : Plan m s t a) (floor : s.floor ≤ t) (stop : t < m.horizon)
    {b : Mark} (h : b ∈ a.labels (m.price t) t) :
    Ready m s b ∧ b.issued = t ∧ (b.zero = false → b.tick < a.finish (m.price t) t) := by
  obtain ⟨birth,released,safe⟩ := plan.available _ (Harvest.label_out h)
  obtain ⟨issue,zero,normal⟩ := Harvest.label_time h
  have start := plan.time
  have coversStart : a.start ≤ b.tick := by
    cases mode : b.zero
    · exact (normal mode).2.1
    · obtain ⟨atNow,empty⟩ := zero mode
      unfold Harvest.limit at empty
      have finish := (plan.none (by omega)).1
      omega
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,issue,?_⟩
  · omega
  · omega
  · omega
  · intro flag
    exact (zero flag).1.trans issue.symm
  · intro flag
    rw [issue]
    exact (normal flag).1
  · omega
  · omega
  · intro _
    omega
  · intro flag
    exact (normal flag).2.2

theorem Harvest.receipt_legal {m : Model} {s : Clocks} {t extra written : Nat}
    {a : Harvest} (plan : Plan m s t a) (nd : a.stacked.Nodup)
    (floor : s.floor ≤ t) (stop : t < m.horizon)
    (chosen : extra ≤ a.limit (m.price t))
    (bill : written ≤ a.limit (m.price t) + extra) :
    Legal m s (a.receiptEvent (m.price t) t extra written) := by
  refine ⟨?_,a.label_pairs _ _ nd,plan.inheritance,?_,?_⟩
  · intro b h
    exact Harvest.label_ready plan floor stop h
  · rw [Harvest.receipt_size]
    exact chosen
  · rw [Harvest.receipt_size]
    exact bill

#print axioms Ticket.Machine.Harvest.receipt_size
#print axioms Ticket.Machine.Harvest.receipt_length
#print axioms Ticket.Machine.Harvest.label_out
#print axioms Ticket.Machine.Harvest.label_pairs
#print axioms Ticket.Machine.Harvest.service_ticks
#print axioms Ticket.Machine.Harvest.service_units
#print axioms Ticket.Machine.Harvest.archive_tick
#print axioms Ticket.Machine.Harvest.receipt_legal
end Ticket.Machine

