import Std

/-!
An integral time grid and unit price tiles. A comparison column is an
arbitrary set of versions with a birth and a death tick. We never require
laminar columns, partitions, contiguous insertion ranges, or containment
between predecessor and successor columns.
-/
namespace Ticket

structure Model where
  horizon : Nat
  born : Nat → Nat
  price : Nat → Nat → Nat   -- tick, version
  falling : ∀ {x u v}, born x ≤ u → u ≤ v → v < horizon → price v x ≤ price u x

structure Column where
  lo : Nat
  hi : Nat
  versions : List Nat

def Available (m : Model) (c : Column) : Prop :=
  c.lo < c.hi ∧ c.hi ≤ m.horizon ∧ (∀ x ∈ c.versions, m.born x ≤ c.lo)

def Covers (c : Column) (x t : Nat) : Prop :=
  x ∈ c.versions ∧ c.lo ≤ t ∧ t < c.hi

def Cover (m : Model) (cs : List Column) : Prop :=
  (∀ c ∈ cs, Available m c) ∧
  (∀ x t, m.born x ≤ t → t < m.horizon → ∃ c ∈ cs, Covers c x t)

def Column.cost (c : Column) (m : Model) :=
  (c.versions.map (m.price c.lo)).sum + (c.hi - c.lo)

def cost (m : Model) (cs : List Column) := (cs.map (fun c => c.cost m)).sum

inductive Slot where
  | material (x height : Nat)
  | rent (tick : Nat)
deriving DecidableEq

def Column.slots (c : Column) (m : Model) : List Slot :=
  c.versions.flatMap (fun x => (List.range (m.price c.lo x)).map (Slot.material x))
  ++ (List.range' c.lo (c.hi-c.lo)).map Slot.rent

theorem slot_count (m : Model) (c : Column) : (c.slots m).length = c.cost m := by
  simp [Column.slots, Column.cost, List.length_flatMap]

/-- An elementary injection bound with no finite set library. -/
theorem capacity {α β : Type} [DecidableEq β] (f : α → β)
    (xs : List α) (ys : List β)
    (inSet : ∀ x ∈ xs, f x ∈ ys)
    (unique : xs.Pairwise (fun x y => f x ≠ f y)) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    obtain ⟨a_ne,tail⟩ := List.pairwise_cons.mp unique
    obtain ⟨a_in,rest⟩ := List.forall_mem_cons.mp inSet
    have rem : ∀ b ∈ as, f b ∈ ys.erase (f a) := by
      intro b hb
      exact (List.mem_erase_of_ne (Ne.symm (a_ne b hb))).mpr (rest b hb)
    have sub := ih (ys.erase (f a)) rem tail
    rw [List.length_erase_of_mem a_in] at sub
    have pos := List.length_pos_of_mem a_in
    simp only [List.length_cons]
    omega

/-- A bill for one unit of price. A service bill uses the instant when
its particular tile is scheduled, not the instant it was issued. -/
inductive Kind where | first | service | archive
deriving DecidableEq

structure Bill where
  x : Nat
  height : Nat
  issue : Nat
  time : Nat
  kind : Kind

def Sound (m : Model) (a : Bill) : Prop :=
  m.born a.x ≤ a.issue ∧ a.issue ≤ a.time ∧ a.time < m.horizon ∧
  (a.kind = .first → a.time = m.born a.x) ∧
  (a.kind ≠ .archive → a.height < m.price a.time a.x) ∧
  (a.kind = .archive → a.time = a.issue)

/-- Three separate pair restrictions. The last rule is about the birth of
the actual charged version and applies to archive charges as well. -/
def Apart (m : Model) (a b : Bill) : Prop :=
  (a.kind = .first → b.kind = .first → a.x = b.x → a.height ≠ b.height) ∧
  (a.kind = .service → b.kind = .service → a.x = b.x → a.height = b.height →
    a.time < b.issue ∨ b.time < a.issue) ∧
  (a.kind ≠ .first → b.kind ≠ .first → a.time = b.time →
    a.issue < m.born b.x ∨ b.issue < m.born a.x)

def Bill.builds (a : Bill) (c : Column) := a.kind = .first ∨ a.issue < c.lo

instance (a : Bill) (c : Column) : Decidable (a.builds c) := by
  unfold Bill.builds
  infer_instance

def Bill.pay (c : Column) (a : Bill) : Slot :=
  if a.builds c then Slot.material a.x a.height else Slot.rent a.time

theorem has_slot {m : Model} {c : Column} {a : Bill}
    (ok : Available m c) (v : Sound m a) (hits : Covers c a.x a.time) :
    Bill.pay c a ∈ c.slots m := by
  obtain ⟨mem,lower,upper⟩ := hits
  obtain ⟨_,_,born⟩ := ok
  obtain ⟨_,_,stop,_,fund,aux⟩ := v
  unfold Bill.pay Column.slots
  split
  next charge =>
    have nonzero : a.kind ≠ .archive := by
      intro z
      have eq := aux z
      rcases charge with first | early
      · rw [first] at z
        contradiction
      · omega
    have enough := fund nonzero
    have monotone := m.falling (born _ mem) lower stop
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨a.x,mem,List.mem_map.mpr ⟨a.height,List.mem_range.mpr (by omega),rfl⟩⟩)
  next =>
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨a.time, List.mem_range'.mpr ?_,rfl⟩
    exact ⟨a.time-c.lo,by omega,by omega⟩

theorem no_double_build {m : Model} {c : Column} {a b : Bill}
    (va : Sound m a) (vb : Sound m b) (p : Apart m a b)
    (ha : Covers c a.x a.time) (hb : Covers c b.x b.time)
    (x : a.x = b.x) (u : a.height = b.height)
    (ga : a.builds c) (gb : b.builds c) : False := by
  obtain ⟨da,_,_,fa,_,za⟩ := va
  obtain ⟨db,_,_,fb,_,zb⟩ := vb
  obtain ⟨_,la,_⟩ := ha
  obtain ⟨_,lb,_⟩ := hb
  have birth : m.born a.x = m.born b.x := congrArg m.born x
  obtain ⟨only,wait,_⟩ := p
  rcases ga with pa | pa <;> rcases gb with pb | pb
  · exact only pa pb x u
  · have f := fa pa
    omega
  · have f := fb pb
    omega
  · have aService : a.kind = .service := by
      cases h : a.kind with
      | first => have f := fa h; omega
      | service => rfl
      | archive => have f := za h; omega
    have bService : b.kind = .service := by
      cases h : b.kind with
      | first => have f := fb h; omega
      | service => rfl
      | archive => have f := zb h; omega
    have gap := wait aService bService x u
    omega

theorem distinct_slots {m : Model} {c : Column} {a b : Bill}
    (ok : Available m c)
    (va : Sound m a) (vb : Sound m b) (p : Apart m a b)
    (ha : Covers c a.x a.time) (hb : Covers c b.x b.time) :
    Bill.pay c a ≠ Bill.pay c b := by
  unfold Bill.pay
  split <;> split
  next ga gb =>
    intro eq
    obtain ⟨x,u⟩ := Slot.material.inj eq
    exact no_double_build va vb p ha hb x u ga gb
  next => simp
  next => simp
  next ga gb =>
    intro eq
    have ka := (not_or.mp ga)
    have kb := (not_or.mp gb)
    have both := p.2.2 ka.1 kb.1 (Slot.rent.inj eq)
    have ba := ok.2.2 a.x ha.1
    have bb := ok.2.2 b.x hb.1
    have ia := ka.2
    have ib := kb.2
    omega

def hits (c : Column) (a : Bill) :=
  decide (a.x ∈ c.versions ∧ c.lo ≤ a.time ∧ a.time < c.hi)

theorem hits_iff (c : Column) (a : Bill) : hits c a = true ↔ Covers c a.x a.time := by
  simp [hits,Covers]

theorem column_bound (m : Model) (c : Column) (bs : List Bill)
    (ok : Available m c) (valid : ∀ b ∈ bs, Sound m b)
    (separated : bs.Pairwise (Apart m)) :
    (bs.filter (hits c)).length ≤ c.cost m := by
  rw [← slot_count]
  apply capacity (Bill.pay c)
  · intro x mem
    obtain ⟨orig,inCol⟩ := List.mem_filter.mp mem
    exact has_slot ok (valid x orig) ((hits_iff _ _).mp inCol)
  · refine List.Pairwise.imp_of_mem ?_ (separated.filter (hits c))
    intro a b ma mb sep
    obtain ⟨ua,ha⟩ := List.mem_filter.mp ma
    obtain ⟨ub,hb⟩ := List.mem_filter.mp mb
    exact distinct_slots ok (valid a ua) (valid b ub) sep
      ((hits_iff _ _).mp ha) ((hits_iff _ _).mp hb)

theorem split_count {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter,h] <;> omega

/-- Weak duality with an unrestricted comparator. Redundancy never
decreases the amount of capacity offered by a family of columns. -/
theorem allocate (m : Model) (cs : List Column) (bs : List Bill)
    (ok : ∀ c ∈ cs, Available m c) (valid : ∀ a ∈ bs, Sound m a)
    (separated : bs.Pairwise (Apart m))
    (present : ∀ a ∈ bs, ∃ c ∈ cs, Covers c a.x a.time) :
    bs.length ≤ cost m cs := by
  induction cs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp
    | cons x xs =>
      obtain ⟨c,impossible,_⟩ := present x (by simp)
      simp at impossible
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have first := column_bound m c bs head valid separated
    let outside := fun a : Bill => !(hits c a)
    have left : ∀ a ∈ bs.filter outside, Sound m a := by
      intro a mem
      exact valid a (List.mem_filter.mp mem).1
    have rem : ∀ a ∈ bs.filter outside, ∃ b ∈ cs, Covers b a.x a.time := by
      intro a mem
      obtain ⟨inList,miss⟩ := List.mem_filter.mp mem
      obtain ⟨b,body,found⟩ := present a inList
      rcases List.mem_cons.mp body with rfl|later
      · have yes := (hits_iff _ _).mpr found
        simp [outside,yes] at miss
      · exact ⟨b,later,found⟩
    have rest := ih (bs.filter outside) tail left (separated.filter outside) rem
    have eq := split_count bs (hits c)
    change (bs.filter (hits c)).length + (bs.filter outside).length = _ at eq
    change _ ≤ (List.map (fun c : Column => c.cost m) (c :: cs)).sum
    simp only [List.map_cons,List.sum_cons]
    change _ ≤ c.cost m + cost m cs
    omega

theorem dual (m : Model) (cs : List Column) (bs : List Bill)
    (cv : Cover m cs) (valid : ∀ a ∈ bs, Sound m a)
    (separated : bs.Pairwise (Apart m)) :
    bs.length ≤ cost m cs := by
  apply allocate m cs bs cv.1 valid separated
  intro a mem
  obtain ⟨b,t,stop,_⟩ := valid a mem
  exact cv.2 a.x a.time (Nat.le_trans b t) stop

#print axioms Ticket.dual
end Ticket
