import Column

namespace Ticket.Path

abbrev File := List Nat
abbrev Frame := List File

def Same (f g : File) := (∀ x ∈ f, x ∈ g) ∧ (∀ x ∈ g, x ∈ f)

instance (f g : File) : Decidable (Same f g) := by
  unfold Same
  infer_instance

def Seen (f : File) (C : Frame) := ∃ g ∈ C, Same f g

instance (f : File) (C : Frame) : Decidable (Seen f C) := by
  unfold Seen
  infer_instance

theorem Same.refl (x : File) : Same x x := ⟨fun _ h => h,fun _ h => h⟩
theorem Same.symm {f g : File} (eq : Same f g) : Same g f := ⟨eq.2,eq.1⟩
theorem Same.trans {f g h : File} (fg : Same f g) (gh : Same g h) : Same f h :=
  ⟨fun x hx => gh.1 x (fg.1 x hx),fun x hx => fg.2 x (gh.2 x hx)⟩

theorem Seen.congr {f g : File} (eq : Same f g) (C : Frame) :
    Seen f C ↔ Seen g C := by
  constructor
  · rintro ⟨x,hx,s⟩
    exact ⟨x,hx,eq.symm.trans s⟩
  · rintro ⟨x,hx,s⟩
    exact ⟨x,hx,eq.trans s⟩

def Unique (C : Frame) := C.Pairwise (fun f g => ¬Same f g)

def New (prev now : Frame) : Frame :=
  now.filter fun f => decide (¬Seen f prev)

theorem mem_new {f : File} {prev now : Frame} :
    f ∈ New prev now ↔ f ∈ now ∧ ¬Seen f prev := by
  simp [New]

def span (f : File) : List Frame → Nat
  | [] => 0
  | now::tail => if Seen f now then 1 + span f tail else 0

theorem span_congr {f g : File} (eq : Same f g) (fs : List Frame) :
    span f fs = span g fs := by
  induction fs with
  | nil => rfl
  | cons C Cs ih => simp only [span,Seen.congr eq C,ih]

theorem span_bound (f : File) (fs : List Frame) : span f fs ≤ fs.length := by
  induction fs with
  | nil => simp [span]
  | cons C Cs ih =>
    simp only [span,List.length_cons]
    split <;> omega

def launch (q i : Nat) (tail : List Frame) (f : File) : Column :=
  ⟨i*q,(i+1+span f tail)*q,f⟩

def emit (q i : Nat) (prev : Frame) : List Frame → List Column
  | [] => []
  | now::tail =>
    ((New prev now).map (launch q i tail)) ++ emit q (i+1) now tail

def columns (q : Nat) (fs : List Frame) := emit q 0 [] fs

def filePrice (m : Model) (q i : Nat) (f : File) := (f.map (m.price (i*q))).sum

def charge (m : Model) (q i : Nat) (prev now : Frame) :=
  ((New prev now).map (filePrice m q i)).sum + now.length*q

def totalFrom (m : Model) (q i : Nat) (prev : Frame) : List Frame → Nat
  | [] => 0
  | now::tail => charge m q i prev now + totalFrom m q (i+1) now tail

def total (m : Model) (q : Nat) (fs : List Frame) := totalFrom m q 0 [] fs

def carry (q : Nat) (prev : Frame) (fs : List Frame) :=
  (prev.map fun f => span f fs*q).sum

theorem sum_concat {α : Type} (a b : List α) (p : α → Nat) :
    ((a++b).map p).sum = (a.map p).sum + (b.map p).sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem sum_add {α : Type} (xs : List α) (p r : α → Nat) :
    (xs.map fun x => p x+r x).sum = (xs.map p).sum+(xs.map r).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

theorem sum_same {α : Type} (xs : List α) (p r : α → Nat)
    (eq : ∀ x ∈ xs, p x = r x) : (xs.map p).sum = (xs.map r).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp eq
    simp [head,ih tail]

theorem sum_zero {α : Type} (xs : List α) (p : α → Nat)
    (zero : ∀ x ∈ xs, p x = 0) : (xs.map p).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp zero
    simp [head,ih tail]

theorem exchange (a b : Frame) (p : File → File → Nat) :
    (a.map fun f => (b.map fun g => p f g).sum).sum =
    (b.map fun g => (a.map fun f => p f g).sum).sum := by
  induction a with
  | nil => exact (sum_zero _ _ (by simp)).symm
  | cons f a ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_add b (fun g => p f g) (fun g => (a.map fun v => p v g).sum)]

theorem row_total (f : File) (C : Frame) (value : Nat) (uniq : Unique C) :
    (C.map fun g => if Same f g then value else 0).sum =
    if Seen f C then value else 0 := by
  induction C with
  | nil => simp [Seen]
  | cons g gs ih =>
    obtain ⟨none,tail⟩ := List.pairwise_cons.mp uniq
    have iff : Seen f (g::gs) ↔ Same f g ∨ Seen f gs := by
      simp [Seen]
    simp only [List.map_cons,List.sum_cons,ih tail,iff]
    by_cases h : Same f g
    · have stop : ¬Seen f gs := by
        rintro ⟨x,hx,eq⟩
        exact none x hx (h.symm.trans eq)
      simp [h,stop]
    · simp [h]

theorem common (A B : Frame) (p : File → Nat)
    (sem : ∀ f g, Same f g → p f = p g) (a : Unique A) (b : Unique B) :
    (A.map fun f => if Seen f B then p f else 0).sum =
    (B.map fun g => if Seen g A then p g else 0).sum := by
  let z := fun (f g : File) => if Same f g then p f else 0
  calc
    _ = (A.map fun f => (B.map fun g => z f g).sum).sum := by
      apply sum_same
      intro f _
      exact (row_total f B (p f) b).symm
    _ = (B.map fun g => (A.map fun f => z f g).sum).sum := exchange A B z
    _ = _ := by
      apply sum_same
      intro g _
      rw [← row_total g A (p g) a]
      apply sum_same
      intro f _
      have h : Same g f ↔ Same f g := ⟨Same.symm,Same.symm⟩
      by_cases e : Same f g
      · simp [z,h,e,sem f g e]
      · simp [z,h,e]

theorem split_frame (prev now : Frame) (p : File → Nat) :
    ((New prev now).map p).sum +
    (now.map fun f => if Seen f prev then p f else 0).sum = (now.map p).sum := by
  induction now with
  | nil => simp [New]
  | cons f fs ih =>
    unfold New at *
    by_cases v : Seen f prev
    · simp [v] at *; omega
    · simp [v] at *; omega

def tenure (q : Nat) (tail : List Frame) (f : File) :=
  (1+span f tail)*q

theorem tenure_sum (q : Nat) (now : Frame) (tail : List Frame) :
    (now.map (tenure q tail)).sum = now.length*q + carry q now tail := by
  induction now with
  | nil => simp [carry]
  | cons f fs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih]
    unfold carry tenure
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem duration_split (q : Nat) (prev now : Frame) (tail : List Frame)
    (a : Unique prev) (b : Unique now) :
    ((New prev now).map (tenure q tail)).sum + carry q prev (now::tail) =
    now.length*q + carry q now tail := by
  have sem : ∀ f g, Same f g → tenure q tail f = tenure q tail g := by
    intro f g h
    simp only [tenure,span_congr h tail]
  have old : carry q prev (now::tail) =
      (prev.map fun f => if Seen f now then tenure q tail f else 0).sum := by
    apply sum_same
    intro f _
    by_cases h : Seen f now <;> simp [h,span,tenure]
  rw [old,common prev now _ sem a b,split_frame,tenure_sum]

theorem launch_price (m : Model) (q i : Nat) (tail : List Frame) (f : File) :
    (launch q i tail f).cost m = filePrice m q i f + tenure q tail f := by
  simp only [Column.cost,launch,filePrice,tenure,Nat.add_mul,Nat.one_mul]
  omega

theorem start_price (m : Model) (q i : Nat) (xs : Frame) (tail : List Frame) :
    cost m (xs.map (launch q i tail)) =
      (xs.map (filePrice m q i)).sum + (xs.map (tenure q tail)).sum := by
  induction xs with
  | nil => simp [cost]
  | cons f fs ih =>
    unfold cost at *
    simp only [List.map_cons,List.sum_cons,ih,launch_price]
    omega

def Clean : List Frame → Prop
  | [] => True
  | C::Cs => Unique C ∧ Clean Cs

theorem cost_from (m : Model) (q i : Nat) (prev : Frame) (fs : List Frame)
    (one : Unique prev) (ok : Clean fs) :
    cost m (emit q i prev fs) + carry q prev fs = totalFrom m q i prev fs := by
  induction fs generalizing i prev with
  | nil =>
    have t : carry q prev [] = 0 := by
      apply sum_zero
      simp [span]
    simp [emit,cost,t,totalFrom]
  | cons now tail ih =>
    obtain ⟨head,rest⟩ := ok
    have chargeTail := ih (i+1) now head rest
    have days := duration_split q prev now tail one head
    have paid := start_price m q i (New prev now) tail
    unfold cost at *
    simp only [emit,sum_concat,paid,totalFrom,charge]
    omega

theorem costs_exact (m : Model) (q : Nat) (fs : List Frame) (ok : Clean fs) :
    cost m (columns q fs) = total m q fs := by
  have price := cost_from m q 0 [] fs (by simp [Unique]) ok
  simpa [columns,total,carry] using price

/-- The current family is a set of finite sets. No order, traditional
merge shape, cardinality bound, or disjointness across files is assumed.
A version born before this frame ends must appear in one of its files.
No file may use a version before this frame's left endpoint. -/
def FrameOK (m : Model) (q i : Nat) (C : Frame) :=
  Unique C ∧
  (∀ f ∈ C, f.Nodup ∧ ∀ x ∈ f, m.born x ≤ i*q) ∧
  (∀ x, m.born x < (i+1)*q → ∃ f ∈ C, x ∈ f)

def Complete (m : Model) (q i : Nat) : List Frame → Prop
  | [] => True
  | now::tail => FrameOK m q i now ∧ Complete m q (i+1) tail

def Legal (m : Model) (q : Nat) (fs : List Frame) :=
  0 < q ∧ m.horizon = fs.length*q ∧ Complete m q 0 fs

theorem clean_of_complete {m : Model} {q i : Nat} {fs : List Frame}
    (ok : Complete m q i fs) : Clean fs := by
  induction fs generalizing i with
  | nil => trivial
  | cons now tail ih =>
    obtain ⟨h,t⟩ := ok
    exact ⟨h.1,ih t⟩

theorem available_from {m : Model} {q i : Nat} (prev : Frame) (fs : List Frame)
    (pos : 0 < q) (endEq : m.horizon = (i + fs.length)*q)
    (ok : Complete m q i fs) :
    ∀ c ∈ emit q i prev fs, Available m c ∧ c.versions.Nodup := by
  induction fs generalizing i prev with
  | nil => simp [emit]
  | cons now tail ih =>
    obtain ⟨step,rest⟩ := ok
    have stop : m.horizon = (i+1+tail.length)*q := by
      rw [endEq,List.length_cons]
      congr 1
      omega
    intro c hc
    simp only [emit,List.mem_append,List.mem_map] at hc
    rcases hc with ⟨f,hf,rfl⟩ | later
    · obtain ⟨uniq,early⟩ := step.2.1 f (mem_new.mp hf).1
      refine ⟨⟨?_,?_,early⟩,uniq⟩
      · simp only [launch,Nat.add_mul,Nat.one_mul]
        omega
      · simp only [launch,stop]
        exact Nat.mul_le_mul_right q (Nat.add_le_add_left (span_bound f tail) _)
    · exact ih now stop rest c later

/-- An appearance belongs to a new column, or to the continuation
of a file from the frame immediately before the suffix. -/
theorem start_or_carry {q i x t : Nat} {prev now : Frame}
    {tail : List Frame} {f : File} (here : f ∈ now) (item : x ∈ f)
    (lo : i*q ≤ t) (hi : t < (i+1+span f tail)*q) :
    (∃ c ∈ emit q i prev (now::tail), Covers c x t) ∨
    (∃ g ∈ prev, x ∈ g ∧ t < (i+span g (now::tail))*q) := by
  by_cases old : Seen f prev
  · obtain ⟨g,hg,same⟩ := old
    have cont : Seen g now := ⟨f,here,same.symm⟩
    right
    refine ⟨g,hg,same.1 _ item,?_⟩
    rw [span,if_pos cont,← span_congr same,←Nat.add_assoc]
    exact hi
  · left
    refine ⟨launch q i tail f,?_,item,lo,hi⟩
    rw [emit]
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨f,mem_new.mpr ⟨here,old⟩,rfl⟩)

theorem cover_from {m : Model} {q i : Nat} (prev : Frame) (fs : List Frame)
    (endEq : m.horizon = (i+fs.length)*q) (ok : Complete m q i fs)
    {x t : Nat} (born : m.born x ≤ t) (start : i*q ≤ t)
    (stop : t < m.horizon) :
    (∃ c ∈ emit q i prev fs, Covers c x t) ∨
    (∃ g ∈ prev, x ∈ g ∧ t < (i+span g fs)*q) := by
  induction fs generalizing i prev with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at endEq
    omega
  | cons now tail ih =>
    obtain ⟨step,rest⟩ := ok
    by_cases early : t < (i+1)*q
    · obtain ⟨f,hf,contains⟩ := step.2.2 x (Nat.lt_of_le_of_lt born early)
      apply start_or_carry hf contains start
      rw [Nat.add_mul (i+1) (span f tail)]
      omega
    · have eq : m.horizon = (i+1+tail.length)*q := by
        rw [endEq,List.length_cons]
        congr 1
        omega
      rcases ih now eq rest (by omega) with ⟨c,hc,hit⟩ | ⟨f,hf,hx,upper⟩
      · left
        refine ⟨c,?_,hit⟩
        rw [emit]
        exact List.mem_append_right _ hc
      · exact start_or_carry hf hx start upper

theorem covers {m : Model} {q : Nat} {fs : List Frame} (h : Legal m q fs) :
    Cover m (columns q fs) := by
  obtain ⟨pos,stop,ok⟩ := h
  have eq : m.horizon = (0+fs.length)*q := by simpa using stop
  constructor
  · intro c mem
    exact (available_from [] fs pos eq ok c mem).1
  · intro x t born endTime
    rcases cover_from [] fs eq ok born (by simp) endTime with hit | ⟨g,hg,_⟩
    · exact hit
    · simp at hg

theorem bridge {m : Model} {q : Nat} {fs : List Frame} (h : Legal m q fs) :
    Cover m (columns q fs) ∧
    cost m (columns q fs) = total m q fs := by
  exact ⟨covers h,costs_exact m q fs (clean_of_complete h.2.2)⟩

theorem dual_path {m : Model} {q : Nat} {fs : List Frame} (h : Legal m q fs)
    (bs : List Bill) (sound : ∀ b ∈ bs, Sound m b)
    (sep : bs.Pairwise (Apart m)) : bs.length ≤ total m q fs := by
  rw [←(bridge h).2]
  exact dual m (columns q fs) bs (covers h) sound sep

/-! Input interface in the original step coordinates. A missing version
index x can be assigned born x = steps. Each raw price is the number
of integral price units to be charged for that version at that step. -/
structure Input where
  steps : Nat
  born : Nat → Nat
  price : Nat → Nat → Nat
  falling : ∀ {x i j}, born x ≤ i → i ≤ j → j < steps → price j x ≤ price i x

def Input.fixed (steps : Nat) (born weight : Nat → Nat) : Input :=
  ⟨steps,born,fun _ x => weight x,by intro _ _ _ _ _ _; exact Nat.le_refl _⟩

def Input.grid (p : Input) (q : Nat) (pos : 0 < q) : Model where
  horizon := p.steps*q
  born := fun x => p.born x*q
  price := fun t x => p.price (t/q) x
  falling := by
    intro x u v existsAt order earlier
    apply p.falling
    · exact (Nat.le_div_iff_mul_le pos).mpr existsAt
    · exact (Nat.le_div_iff_mul_le pos).mpr
        (Nat.le_trans (Nat.div_mul_le_self u q) order)
    · exact (Nat.div_lt_iff_lt_mul pos).mpr earlier

def OriginalAt (p : Input) (i : Nat) (C : Frame) :=
  Unique C ∧ (∀ f ∈ C, f.Nodup) ∧
  (∀ x, p.born x ≤ i ↔ ∃ f ∈ C, x ∈ f)

def OriginalFrom (p : Input) (i : Nat) : List Frame → Prop
  | [] => True
  | now::tail => OriginalAt p i now ∧ OriginalFrom p (i+1) tail

def Original (p : Input) (fs : List Frame) :=
  p.steps = fs.length ∧ OriginalFrom p 0 fs

def buildFrom (p : Input) (i : Nat) (prev : Frame) : List Frame → Nat
  | [] => 0
  | now::tail =>
    ((New prev now).map fun f => (f.map (p.price i)).sum).sum +
    buildFrom p (i+1) now tail

def build (p : Input) (fs : List Frame) := buildFrom p 0 [] fs

def reads (fs : List Frame) := (fs.map List.length).sum

theorem grid_frame {p : Input} {q i : Nat} {C : Frame}
    (pos : 0 < q) (ok : OriginalAt p i C) :
    FrameOK (p.grid q pos) q i C := by
  obtain ⟨unique,sets,coversAll⟩ := ok
  refine ⟨unique,?_,?_⟩
  · intro f hf
    refine ⟨sets f hf,?_⟩
    intro x hx
    have born := (coversAll x).mpr ⟨f,hf,hx⟩
    exact Nat.mul_le_mul_right q born
  · intro x early
    change p.born x*q < (i+1)*q at early
    have within : p.born x*q/q < i+1 := (Nat.div_lt_iff_lt_mul pos).mpr early
    rw [Nat.mul_div_cancel _ pos] at within
    exact (coversAll x).mp (by omega)

theorem grid_from {p : Input} {q i : Nat} {fs : List Frame}
    (pos : 0 < q) (ok : OriginalFrom p i fs) :
    Complete (p.grid q pos) q i fs := by
  induction fs generalizing i with
  | nil => trivial
  | cons now tail ih =>
    obtain ⟨head,rest⟩ := ok
    exact ⟨grid_frame pos head,ih rest⟩

theorem grid_legal {p : Input} {q : Nat} {fs : List Frame}
    (pos : 0 < q) (ok : Original p fs) :
    Legal (p.grid q pos) q fs := by
  refine ⟨pos,?_,grid_from pos ok.2⟩
  exact congrArg (fun n => n*q) ok.1

theorem grid_total_from (p : Input) {q : Nat} (pos : 0 < q)
    (i : Nat) (prev : Frame) (fs : List Frame) :
    totalFrom (p.grid q pos) q i prev fs = buildFrom p i prev fs + reads fs*q := by
  induction fs generalizing i prev with
  | nil => simp [totalFrom,buildFrom,reads]
  | cons now tail ih =>
    have rr : reads (now::tail) = now.length + reads tail := by
      simp [reads]
    rw [totalFrom,ih,buildFrom,rr,Nat.add_mul]
    have value : filePrice (p.grid q pos) q i = (fun f : File => (f.map (p.price i)).sum) := by
      funext f
      simp only [filePrice, Input.grid,Nat.mul_div_cancel _ pos]
    rw [charge,value]
    omega

theorem grid_total (p : Input) {q : Nat} (pos : 0 < q) (fs : List Frame) :
    total (p.grid q pos) q fs = build p fs + reads fs*q :=
  grid_total_from p pos 0 [] fs

/-- Prices are in tick units already. A step's read costs exactly q
ticks per component. There is no constant overhead or inequality. -/
theorem grid_bridge {p : Input} {q : Nat} {fs : List Frame}
    (pos : 0 < q) (ok : Original p fs) :
    Cover (p.grid q pos) (columns q fs) ∧
    cost (p.grid q pos) (columns q fs) = build p fs + reads fs*q := by
  obtain ⟨legal,price⟩ := bridge (grid_legal pos ok)
  exact ⟨legal,price.trans (grid_total p pos fs)⟩

theorem unit_bridge {p : Input} {fs : List Frame} (ok : Original p fs) :
    Cover (p.grid 1 (by decide)) (columns 1 fs) ∧
    cost (p.grid 1 (by decide)) (columns 1 fs) = build p fs + reads fs := by
  simpa using grid_bridge (q:=1) (by decide) ok

theorem grid_dual {p : Input} {q : Nat} {fs : List Frame}
    (pos : 0 < q) (ok : Original p fs) (bs : List Bill)
    (sound : ∀ b ∈ bs, Sound (p.grid q pos) b)
    (sep : bs.Pairwise (Apart (p.grid q pos))) :
    bs.length ≤ build p fs + reads fs*q := by
  rw [← (grid_bridge pos ok).2]
  exact dual _ _ bs (grid_bridge pos ok).1 sound sep

def Input.scaled (p : Input) (q : Nat) : Input where
  steps := p.steps
  born := p.born
  price := fun i x => p.price i x*q
  falling := by
    intro x i j born ord stop
    exact Nat.mul_le_mul_right q (p.falling born ord stop)

theorem scaled_from {p : Input} {i : Nat} {fs : List Frame} (q : Nat)
    (ok : OriginalFrom p i fs) : OriginalFrom (p.scaled q) i fs := by
  induction fs generalizing i with
  | nil => trivial
  | cons _ _ ih =>
    obtain ⟨first,rest⟩ := ok
    exact ⟨first,ih rest⟩

theorem sum_scaled {α : Type} (p : α → Nat) (xs : List α) (q : Nat) :
    (xs.map fun x => p x*q).sum = (xs.map p).sum*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

theorem scale_build (p : Input) (q i : Nat) (prev : Frame) (fs : List Frame) :
    buildFrom (p.scaled q) i prev fs = buildFrom p i prev fs*q := by
  induction fs generalizing i prev with
  | nil => simp [buildFrom]
  | cons now tail ih =>
    have file : (fun f : File => (f.map ((p.scaled q).price i)).sum) =
        (fun f : File => (f.map (p.price i)).sum*q) := by
      funext f
      exact sum_scaled (p.price i) f q
    rw [buildFrom,buildFrom,ih,file,
      sum_scaled (fun f : File => (f.map (p.price i)).sum),Nat.add_mul]

theorem scaled_bridge {p : Input} {q : Nat} {fs : List Frame}
    (pos : 0 < q) (ok : Original p fs) :
    Cover ((p.scaled q).grid q pos) (columns q fs) ∧
    cost ((p.scaled q).grid q pos) (columns q fs) = (build p fs + reads fs)*q := by
  have valid : Original (p.scaled q) fs := ⟨ok.1,scaled_from q ok.2⟩
  obtain ⟨cv,fee⟩ := grid_bridge pos valid
  refine ⟨cv,?_⟩
  rw [fee,Nat.add_mul]
  exact congrArg (fun n => n+reads fs*q) (scale_build p q 0 [] fs)

/-! Exact inverse semantics. The set of components active during any
tick of step k is exactly the set of files in its input frame. -/
def Shows (f : File) : List Frame → Nat → Prop
  | [], _ => False
  | C::_, 0 => Seen f C
  | _::Cs, k+1 => Shows f Cs k

def Active (cs : List Column) (f : File) (t : Nat) :=
  ∃ c ∈ cs, Same f c.versions ∧ c.lo ≤ t ∧ t < c.hi

theorem active_append (a b : List Column) (f : File) (t : Nat) :
    Active (a++b) f t ↔ Active a f t ∨ Active b f t := by
  simp [Active,or_and_right,exists_or]

theorem emit_lower (q i : Nat) (prev : Frame) (fs : List Frame) :
    ∀ c ∈ emit q i prev fs, i*q ≤ c.lo := by
  induction fs generalizing i prev with
  | nil => simp [emit]
  | cons now tail ih =>
    intro c hc
    simp only [emit,List.mem_append,List.mem_map] at hc
    rcases hc with ⟨f,_,rfl⟩ | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.mul_le_mul_right q (Nat.le_succ i)) (ih (i+1) now c h)

theorem in_run {i k q r t : Nat}
    (lo : (i+k)*q ≤ t) (hi : t < (i+k+1)*q) :
    t < (i+1+r)*q ↔ k < 1+r := by
  constructor
  · intro endTime
    by_cases yes : k < 1+r
    · exact yes
    · have m := Nat.mul_le_mul_right q (show i+1+r ≤ i+k by omega)
      omega
  · intro step
    have m := Nat.mul_le_mul_right q (show i+k+1 ≤ i+1+r by omega)
    omega

theorem head_active {i k q t : Nat} {prev now : Frame} {tail : List Frame} {f : File}
    (lo : (i+k)*q ≤ t) (hi : t < (i+k+1)*q) :
    Active ((New prev now).map (launch q i tail)) f t ↔
    ¬Seen f prev ∧ k < span f (now::tail) := by
  constructor
  · rintro ⟨c,hc,same,_,endTime⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    obtain ⟨inFrame,novel⟩ := mem_new.mp hg
    change Same f g at same
    have here : Seen f now := ⟨g,inFrame,same⟩
    refine ⟨fun old => novel ((Seen.congr same prev).mp old),?_⟩
    rw [span,if_pos here,span_congr same]
    exact (in_run lo hi).mp endTime
  · rintro ⟨newFile,alive⟩
    have present : Seen f now := by
      by_cases yes : Seen f now
      · exact yes
      · simp [span,yes] at alive
    rw [span,if_pos present] at alive
    obtain ⟨g,hg,same⟩ := present
    have no : ¬Seen g prev := fun old => newFile ((Seen.congr same prev).mpr old)
    refine ⟨launch q i tail g,List.mem_map.mpr ⟨g,mem_new.mpr ⟨hg,no⟩,rfl⟩,
      same,?_,?_⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right q (Nat.le_add_right i k)) lo
    · rw [span_congr same] at alive
      exact (in_run lo hi).mpr alive

theorem exact_from {i k q t : Nat} (prev : Frame) (fs : List Frame) (f : File)
    (lo : (i+k)*q ≤ t) (hi : t < (i+k+1)*q) :
    Shows f fs k ↔ Active (emit q i prev fs) f t ∨
    (Seen f prev ∧ k < span f fs) := by
  induction fs generalizing i k prev with
  | nil => simp [Shows,emit,Active,span]
  | cons now tail ih =>
    rw [emit,active_append,head_active lo hi]
    have combine : ∀ (p u v : Prop), ((¬p ∧ v) ∨ u) ∨ (p ∧ v) ↔ u ∨ v := by
      intro p u v
      by_cases h : p <;> simp [h,or_comm]
    rw [combine]
    cases k with
    | zero =>
      have absent : ¬Active (emit q (i+1) now tail) f t := by
        rintro ⟨c,mem,_,started,_⟩
        have after := emit_lower q (i+1) now tail c mem
        simp only [Nat.add_zero] at hi
        omega
      by_cases present : Seen f now <;> simp [Shows,absent,span,present] <;> omega
    | succ k =>
      have e : i + k.succ = i+1+k := by omega
      rw [e] at lo hi
      rw [Shows,ih (i:=i+1) now lo hi]
      by_cases present : Seen f now
      · simp only [span,if_pos present,and_iff_right present]
        have iff : k.succ < 1 + span f tail ↔ k < span f tail := by omega
        rw [iff]
      · simp [span,present]

theorem exact_frames (q : Nat) (fs : List Frame) (f : File) {k t : Nat}
    (lo : k*q ≤ t) (hi : t < (k+1)*q) :
    Shows f fs k ↔ Active (columns q fs) f t := by
  have a := exact_from (i:=0) (k:=k) (q:=q) (t:=t) [] fs f
    (by simpa using lo) (by simpa using hi)
  simpa [columns,Seen] using a

/-- span identifies the *first* absent frame, including the case
of falling off the end of the list. -/
theorem absent_after (f : File) (fs : List Frame) :
    ¬Shows f fs (span f fs) := by
  induction fs with
  | nil => simp [Shows]
  | cons now tail ih =>
    by_cases here : Seen f now
    · rw [span,if_pos here,Nat.add_comm,Shows]
      exact ih
    · rw [span,if_neg here,Shows]
      exact here

theorem uninterrupted (f : File) (fs : List Frame) (k : Nat)
    (inside : k < span f fs) : Shows f fs k := by
  induction fs generalizing k with
  | nil => simp [span] at inside
  | cons now tail ih =>
    rw [span] at inside
    split at inside
    next here =>
      cases k with
      | zero => exact here
      | succ k => exact ih k (by omega)
    next => omega

def Prior (f : File) (prev : Frame) (fs : List Frame) : Nat → Prop
  | 0 => Seen f prev
  | k+1 => Shows f fs k

def WholeRun (q i : Nat) (prev : Frame) (fs : List Frame) (c : Column) :=
  ∃ first len : Nat,
    0 < len ∧ first+len ≤ fs.length ∧
    c.lo = (i+first)*q ∧ c.hi = (i+first+len)*q ∧
    ¬Prior c.versions prev fs first ∧
    (∀ k, k < len → Shows c.versions fs (first+k)) ∧
    ¬Shows c.versions fs (first+len)

theorem maximal_from (q i : Nat) (prev : Frame) (fs : List Frame) :
    ∀ c ∈ emit q i prev fs, WholeRun q i prev fs c := by
  induction fs generalizing i prev with
  | nil => simp [emit]
  | cons now tail ih =>
    intro c mem
    simp only [emit,List.mem_append,List.mem_map] at mem
    rcases mem with ⟨f,start,rfl⟩ | later
    · obtain ⟨here,prior⟩ := mem_new.mp start
      have seen : Seen f now := ⟨f,here,Same.refl f⟩
      refine ⟨0,span f (now::tail),?_,?_,rfl,?_,prior,?_,?_⟩
      · rw [span,if_pos seen]
        omega
      · rw [Nat.zero_add]
        exact span_bound _ _
      · simp only [launch,span,if_pos seen,Nat.add_zero,Nat.add_assoc]
      · intro k inside
        rw [Nat.zero_add]
        exact uninterrupted _ _ k inside
      · rw [Nat.zero_add]
        exact absent_after _ _
    · obtain ⟨n,len,positive,bound,l,r,prior,inside,after⟩ := ih (i+1) now c later
      refine ⟨n+1,len,positive,?_,?_,?_,?_,?_,?_⟩
      · rw [List.length_cons]
        omega
      · rw [l,show i+1+n = i+(n+1) by omega]
      · rw [r,show i+1+n = i+(n+1) by omega]
      · cases n <;> exact prior
      · intro k inRange
        rw [show n+1+k = (n+k)+1 by omega,Shows]
        exact inside k inRange
      · rw [show n+1+len = (n+len)+1 by omega,Shows]
        exact after

theorem maximal_runs (q : Nat) (fs : List Frame) :
    ∀ c ∈ columns q fs, WholeRun q 0 [] fs c := maximal_from q 0 [] fs


def Ordered (c d : Column) := Same c.versions d.versions → c.hi ≤ d.lo

theorem next_start (q i : Nat) (prev : Frame) (fs : List Frame) (f : File)
    (seen : Seen f prev) :
    ∀ c ∈ emit q i prev fs, Same f c.versions → (i+span f fs)*q ≤ c.lo := by
  induction fs generalizing i prev with
  | nil => simp [emit]
  | cons now tail ih =>
    intro c hc eq
    by_cases here : Seen f now
    · rw [span,if_pos here,←Nat.add_assoc]
      simp only [emit,List.mem_append,List.mem_map] at hc
      rcases hc with ⟨g,novel,rfl⟩ | later
      · have conflict := (mem_new.mp novel).2
        exact False.elim (conflict ((Seen.congr eq prev).mp seen))
      · exact ih (i+1) now here c later eq
    · rw [span,if_neg here,Nat.add_zero]
      exact emit_lower _ _ _ _ c hc

theorem ordered_from (q i : Nat) (prev : Frame) (fs : List Frame)
    (ok : Clean fs) : (emit q i prev fs).Pairwise Ordered := by
  induction fs generalizing i prev with
  | nil => simp [emit]
  | cons now tail ih =>
    obtain ⟨head,rest⟩ := ok
    rw [emit,List.pairwise_append]
    refine ⟨?_,ih (i+1) now rest,?_⟩
    · rw [List.pairwise_map]
      have uniq : Unique (New prev now) := List.Pairwise.filter _ head
      unfold Unique at uniq
      apply List.Pairwise.imp_of_mem _ uniq
      intro f g _ _ different equal
      exact False.elim (different equal)
    · intro c hc d hd eq
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hc
      have seen : Seen f now := ⟨f,(mem_new.mp hf).1,Same.refl _⟩
      exact next_start q (i+1) now tail f seen d hd eq

theorem ordered_runs (q : Nat) {fs : List Frame} (ok : Clean fs) :
    (columns q fs).Pairwise Ordered := ordered_from q 0 [] fs ok

theorem faithful {m : Model} {q : Nat} {fs : List Frame} (ok : Legal m q fs) :
    Cover m (columns q fs) ∧
    cost m (columns q fs) = total m q fs ∧
    (∀ c ∈ columns q fs, WholeRun q 0 [] fs c ∧ c.versions.Nodup) ∧
    (columns q fs).Pairwise Ordered ∧
    (∀ f k t, k*q ≤ t → t < (k+1)*q →
      (Shows f fs k ↔ Active (columns q fs) f t)) := by
  obtain ⟨valid,equal⟩ := bridge ok
  refine ⟨valid,equal,?_,ordered_runs q (clean_of_complete ok.2.2),?_⟩
  · intro c hc
    have stop : m.horizon = (0+fs.length)*q := by simpa using ok.2.1
    exact ⟨maximal_runs q fs c hc,(available_from [] fs ok.1 stop ok.2.2 c hc).2⟩
  · intro f k t
    exact exact_frames q fs f

theorem original_from_iff {p : Input} (i : Nat) (fs : List Frame) :
    OriginalFrom p i fs ↔ ∀ j, ∀ h : j < fs.length, OriginalAt p (i+j) fs[j] := by
  induction fs generalizing i with
  | nil => simp [OriginalFrom]
  | cons C Cs ih =>
    rw [OriginalFrom,ih]
    constructor
    · rintro ⟨first,later⟩ j h
      cases j with
      | zero => exact first
      | succ j =>
        rw [List.getElem_cons_succ,show i+j.succ = i+1+j by omega]
        exact later j (by simpa using h)
    · intro all
      refine ⟨all 0 (by simp),?_⟩
      intro j h
      have t := all (j+1) (by simpa using h)
      rw [List.getElem_cons_succ,show i+(j+1) = i+1+j by omega] at t
      exact t

theorem original_iff {p : Input} {fs : List Frame} :
    Original p fs ↔ p.steps = fs.length ∧
      ∀ j, ∀ h : j < fs.length, OriginalAt p j fs[j] := by
  simp only [Original,original_from_iff,Nat.zero_add]

theorem shows_at {f : File} {fs : List Frame} {k : Nat} (h : k < fs.length) :
    Shows f fs k ↔ Seen f fs[k] := by
  induction fs generalizing k with
  | nil => simp at h
  | cons C Cs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Shows,List.getElem_cons_succ]
      exact ih (by simpa using h)

theorem active_at {q k t : Nat} {fs : List Frame} {f : File} (h : k < fs.length)
    (lo : k*q ≤ t) (hi : t < (k+1)*q) :
    Seen f fs[k] ↔ Active (columns q fs) f t := by
  rw [← shows_at h]
  exact exact_frames q fs f lo hi

theorem unit_dual {p : Input} {fs : List Frame}
    (ok : Original p fs) (bs : List Bill)
    (sound : ∀ b ∈ bs, Sound (p.grid 1 (by decide)) b)
    (sep : bs.Pairwise (Apart (p.grid 1 (by decide)))) :
    bs.length ≤ build p fs + reads fs := by
  simpa using grid_dual (q:=1) (by decide) ok bs sound sep

theorem scaled_dual {p : Input} {q : Nat} {fs : List Frame}
    (pos : 0 < q) (ok : Original p fs) (bs : List Bill)
    (sound : ∀ b ∈ bs, Sound ((p.scaled q).grid q pos) b)
    (sep : bs.Pairwise (Apart ((p.scaled q).grid q pos))) :
    bs.length ≤ (build p fs + reads fs)*q := by
  rw [← (scaled_bridge pos ok).2]
  exact dual _ _ bs (scaled_bridge pos ok).1 sound sep

#print axioms Ticket.Path.bridge
#print axioms Ticket.Path.dual_path
#print axioms Ticket.Path.grid_bridge
#print axioms Ticket.Path.unit_bridge
#print axioms Ticket.Path.scaled_bridge
#print axioms Ticket.Path.grid_dual
#print axioms Ticket.Path.unit_dual
#print axioms Ticket.Path.scaled_dual
#print axioms Ticket.Path.maximal_runs
#print axioms Ticket.Path.ordered_runs
#print axioms Ticket.Path.exact_frames
#print axioms Ticket.Path.faithful
#print axioms Ticket.Path.original_iff
#print axioms Ticket.Path.active_at
end Ticket.Path

