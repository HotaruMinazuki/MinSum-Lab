import TSState

namespace Ticket.Threshold
open Machine

def Site.boxes (a : Site) (t : Nat) := if a.locked=[] then [] else [a.made t]

variable {m : Model} {h : Log} {t l : Nat} {a : Site}

theorem Site.floor (a : Site) (t : Nat) : a.base.due ≤ a.E t :=
  Nat.le_add_right _ _

theorem ReadySite.issue_good (ok : ReadySite m h t l a) : More m h (a.issued t) := by
  apply stamped_mint ok.stamped
  have sub := (List.filter_append_perm (expired t) (jobs a.locked)).map tag
  rw [List.map_append] at sub
  exact (List.pairwise_append.mp (sub.symm.nodup ok.pure.separate)).1

theorem ReadySite.issue_inside (ok : ReadySite m h t l a) {b : Mark}
    (mem : b ∈ a.issued t) : b.issued=t ∧ a.base.due ≤ b.tick ∧ b.tick < a.E t := by
  obtain ⟨_,_,lo,hi⟩ := (mint_mem mem).2
  rw [List.length_map] at hi
  exact ⟨(ok.stamped _ mem).2.1,lo,hi⟩

theorem ReadySite.low_room (ok : ReadySite m h t l a) {f : Nat}
    (all : l ≤ f) (balance : f+rent t a.locked ≤ a.base.due) :
    Room t a.base.due (jobs a.locked) := by
  intro u tu
  by_cases before : u ≤ f
  · have supply := ok.under tu
    omega
  · have gone : left u (jobs a.locked)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨haveIt,lo⟩ := left_mem.mp hj
      have doneAt := ok.last j haveIt
      omega
    rw [gone,List.length_nil]
    omega

theorem ReadySite.high_room (ok : ReadySite m h t l a) {x : Box} {ys : List Box}
    (member : x ∈ a.todo) (balance : x.due+rent t a.locked ≤ a.base.due) :
    Room t a.base.due (jobs (a.grow t x ys).locked) := by
  have file := ok.todo x member
  intro u tu
  change (left u (jobs (a.locked++[x]))).length ≤ _
  simp only [jobs_add,jobs_cons,jobs_nil,List.append_nil,left_add,List.length_append]
  have last := file.fits u tu
  by_cases before : u ≤ x.due
  · have earlier := ok.under tu
    omega
  · have gone : left u (jobs a.locked)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨haveIt,lo⟩ := left_mem.mp hj
      have doneAt := ok.last j haveIt
      have high := file.low
      omega
    rw [gone,List.length_nil]
    omega

theorem ReadySite.made_ok (ok : ReadySite m h t l a) (nonempty : a.locked ≠ [])
    (fit : Room t a.base.due (jobs a.locked)) {f : Nat} (early : f ≤ a.base.due) :
    BoxOK m h t f (a.E t) (a.made t) := by
  refine ⟨Nat.le_trans early (a.floor t),Nat.le_refl _,?_,
    ok.pure.replace (Nat.le_of_lt ok.future),fit.renewed⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil a.locked nonempty
  have pos := (ok.locked x hx).1.positive
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil x.jobs (by
    intro no
    rw [no,List.length_nil] at pos
    omega)
  change 0 < (renew _ _ _).length
  rw [renew_length]
  exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨x,hx,hb⟩)

theorem ReadySite.later_funds (ok : ReadySite m h t l a) {f : Nat} (lo : l ≤ f)
    (hi : f ≤ a.base.due) (reach : a.base.due ≤ f+rent t a.locked) :
    a.E t-f ≤ a.certain t + (done f (a.made t).jobs).length := by
  have old : ∀ b ∈ jobs a.locked, b.tick<f :=
    fun b hb => Nat.lt_of_lt_of_le (ok.last b hb) lo
  simp only [Site.made,ready_at old hi,Site.E,Site.certain]
  omega

theorem ReadySite.pack_fee (ok : ReadySite m h t l a) (pay : IDs → Nat)
    (maxFee : ∀ k, pay k ≤ total (m.price t) k) :
    pay (a.made t).ids+(a.E t-t)+a.certain t ≤
      a.base.due-t+rent t a.locked+3*(a.issued t).length := by
  have price := maxFee (ids a.locked)
  rw [ok.pure.tally] at price
  have split := volume t (jobs a.locked)
  have bank := ok.under (Nat.le_refl _)
  have grows := ok.future
  simp only [Site.made,Site.E,Site.certain,Site.issued,issue_length]
  omega

theorem Site.boxes_count (a : Site) (t : Nat) : (a.boxes t).length ≤ a.locked.length := by
  unfold Site.boxes
  split
  · simp
  · rename_i nonempty
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.length_pos_of_mem hb

@[simp] theorem Site.boxes_ids (a : Site) (t : Nat) : ids (a.boxes t)=ids a.locked := by
  unfold Site.boxes
  split
  · rename_i eq
    simp [eq]
  · simp [Site.made]

theorem Site.boxes_keep (a : Site) (t : Nat) {b : Mark} (mem : b ∈ a.issued t) :
    b ∈ jobs (a.boxes t) := by
  unfold Site.boxes
  split
  · rename_i eq
    simp [Site.issued,eq,issue,done,Mint] at mem
  · rw [jobs_cons]
    exact List.mem_append_left _ (List.mem_append_left _ mem)

theorem ReadySite.boxes_fee (ok : ReadySite m h t l a) (pay : IDs → Nat)
    (maxFee : ∀ k, pay k ≤ total (m.price t) k) :
    fee pay (a.boxes t)+rent t (a.boxes t) ≤
      a.base.due-t+rent t a.locked+3*(a.issued t).length := by
  unfold Site.boxes
  split
  · simp
  · have cost := ok.pack_fee pay maxFee
    simp only [fee_cons,fee_nil,rent_cons,rent_nil,Nat.add_zero]
    change pay (a.made t).ids + (a.E t-t) ≤ _
    omega

theorem ReadySite.boxes_good (ok : ReadySite m h t l a)
    (fit : Room t a.base.due (jobs a.locked)) (f d : Nat)
    (early : f ≤ a.base.due) (big : a.E t ≤ d) :
    ∀ x ∈ a.boxes t, BoxOK m h t f d x := by
  unfold Site.boxes
  split
  · simp
  · rename_i nonempty
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact (ok.made_ok nonempty fit early).weaken (Nat.le_refl _) big

#print axioms ReadySite.made_ok
#print axioms ReadySite.later_funds
#print axioms ReadySite.pack_fee
end Ticket.Threshold
