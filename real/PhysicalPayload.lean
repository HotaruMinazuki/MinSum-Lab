import CurrentIO

/-!
The exact output-fee ledger is valid for every block tariff. Taking the
indicator tariff of a single size shows that even the multiset of payload
sizes emitted by the machine agrees with the mathematical cover path.
-/
namespace Ticket.LSM.Resident
open Machine Machine.Raw Machine.Leftist.View Continuum Dyadic
noncomputable section

def amounts (k : Schema) (xs : List IDs) (p : Fees) (i : Nat) (f : IDs) :=
  ((Descriptor.heads k (arrived xs i) f).map (p i)).sum

def publications (k : Schema) (xs : List IDs) (p : Fees) (i : Nat) :
    List Descriptor.Action → List ℝ
  | [] => []
  | a::as => (a.tasks.map fun j => amounts k xs p i j.target) ++ publications k xs p (i+1) as

def measurements (k : Mode) (p : Fees) (i : Nat) (prev : Path.Frame) :
    List Path.Frame → List ℝ
  | [] => []
  | c::cs => ((Path.New prev c).map fun f => (f.map (bill k p i f)).sum) ++
      measurements k p (i+1) c cs

def delivered (k : Schema) (xs : List IDs) (p : Fees) (plan : List Descriptor.Action) :=
  (publications k xs p 0 plan).sum + (Descriptor.probes plan : ℝ)

def invoice (k : Schema) (xs : List IDs) (p : Fees) (cs : List Path.Frame) :=
  Continuum.cost none (price k xs p) cs

theorem count_by (x : ℝ) (as : List ℝ) :
    (as.map fun y => if x = y then 1 else 0).sum = (as.count x : Nat) := by
  induction as with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases same : x = y
    · simp [same,Nat.add_comm]
    · simp [same,Ne.symm same]

theorem histogram {as bs : List ℝ}
    (eq : ∀ f : ℝ → Nat, (as.map f).sum = (bs.map f).sum) : as.Perm bs := by
  apply List.perm_iff_count.mpr
  intro x
  rw [← count_by,← count_by]
  apply eq

theorem pub_bill (k : Schema) (xs : List IDs) (p : Fees) (b : ℝ → Nat)
    (i : Nat) (plan : List Descriptor.Action) :
    ((publications k xs p i plan).map b).sum =
      Descriptor.writesFrom (Descriptor.blocks b k xs p) i plan := by
  induction plan generalizing i with
  | nil => rfl
  | cons a as ih =>
    rw [publications,List.map_append,sum_join,ih,Descriptor.writesFrom,List.map_map]
    rfl

theorem data_bill (k : Mode) (p : Fees) (b : ℝ → Nat) (i : Nat) (prev : Path.Frame)
    (cs : List Path.Frame) :
    ((measurements k p i prev cs).map b).sum =
      Retirement.writesFrom (Retirement.tariff b k p) i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [measurements,List.map_append,sum_join,ih,Retirement.writesFrom,List.map_map]
    rfl

theorem volume (k : Mode) (p : Fees) (i : Nat) (prev : Path.Frame)
    (cs : List Path.Frame) :
    (measurements k p i prev cs).sum = Continuum.buildFrom k p i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [measurements,Latest.add_rows,ih,Continuum.buildFrom]

variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers}

theorem multiset (u : valid xs) (ord : LSM.Ordered k xs) (p : Fees) (obs : Answers) :
    (publications k xs p 0 (Descriptor.run k xs obs)).Perm
      (measurements (some k) p 0 [] (Latest.output k xs obs)) := by
  apply histogram
  intro b
  rw [pub_bill,data_bill]
  exact (Descriptor.exact_fees ord u obs (Descriptor.aligned ord u b p)).2

theorem actual (u : valid xs) (ord : LSM.Ordered k xs) (p : Fees) (obs : Answers) :
    delivered k xs p (Descriptor.run k xs obs) =
      Continuum.cost (some k) p (Latest.output k xs obs) := by
  rw [delivered,permSum (multiset u ord p obs),volume,Descriptor.exact_probes ord u]
  rfl

theorem simpler (k : Schema) (xs : List IDs) (p : Fees) (plan : List Descriptor.Action) :
    delivered k xs (price k xs p) plan = delivered k xs p plan := by
  have same : amounts k xs (price k xs p) = amounts k xs p := by
    funext i f
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact if_pos (Descriptor.mem_heads.mp hx).2
  have aux (i : Nat) :
      publications k xs (price k xs p) i plan = publications k xs p i plan := by
    induction plan generalizing i with
    | nil => rfl
    | cons a as ih => rw [publications,publications,same,ih]
  rw [delivered,delivered,aux]

theorem nonneg_list (nn : Nonneg k xs p) {cs : List Path.Frame} {t : Nat}
    (stop : t + cs.length ≤ xs.length) (prev : Path.Frame)
    (hold : ∀ j, ∀ hj : j < cs.length, At k xs (t+j) cs[j]) :
    ∀ y ∈ measurements none (price k xs p) t prev cs, 0 ≤ y := by
  induction cs generalizing t prev with
  | nil => intro _ h; contradiction
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have now : At k xs t c := hold 0 (Nat.zero_lt_succ _)
    intro y hy
    rcases List.mem_append.mp hy with first|later
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp first
      apply Blocks.sum_nonneg
      intro x hx
      exact feasible nn t (by omega) x ((now.1 f (Path.mem_new.mp hf).1).2 hx)
    · apply ih (t:=t+1) (by omega) c _ y later
      intro j hj
      rw [show t+1+j=t+(j+1) by omega]
      exact hold (j+1) (Nat.succ_lt_succ hj)

theorem floor_compare {a b : List ℝ}
    (nonnegative : ∀ y ∈ b, 0 ≤ y)
    (le : ∀ m : Nat, ((a.map fun z => ⌊(m : ℝ)*z⌋₊).sum : Nat) ≤
                       (b.map fun z => ⌊(m : ℝ)*z⌋₊).sum) : a.sum ≤ b.sum := by
  by_contra! bad
  have pos := sub_pos.mpr bad
  obtain ⟨m,big⟩ := exists_nat_gt ((a.length : ℝ)/(a.sum-b.sum))
  have tiny := (div_lt_iff₀ pos).mp big
  let f := fun z : ℝ => ⌊(m : ℝ)*z⌋₊
  have upper : ((b.map f).sum : Nat) ≤ (m : ℝ)*b.sum := by
    clear le bad pos tiny big
    induction b with
    | nil => simp
    | cons x b ih =>
      obtain ⟨here,tail⟩ := List.forall_mem_cons.mp nonnegative
      rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) here)) (ih tail)
  have lower : (m : ℝ)*a.sum ≤ ((a.map f).sum : Nat) + (a.length : ℝ) := by
    clear le bad pos tiny big
    induction a with
    | nil => simp
    | cons x a ih =>
      have first : (m : ℝ)*x ≤ (f x : ℝ)+1 := (Nat.lt_floor_add_one _).le
      rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add,List.length_cons,
        Nat.cast_succ]
      linarith only [ih,first]
  have mid : (((a.map f).sum : Nat) : ℝ) ≤ ((b.map f).sum : Nat) := Nat.cast_le.mpr (le m)
  linarith only [lower,upper,mid,tiny]

theorem real_transfer (ord : LSM.Ordered k xs) (u : valid xs)
    (nn : Nonneg k xs p) {cs : List Path.Frame} (hold : Holds k xs cs) :
    Continuum.cost (some k) (price k xs p) (cs.map (lift k xs)) ≤ invoice k xs p cs := by
  have aux (m : Nat) :
      (((measurements (some k) (price k xs p) 0 [] (cs.map (lift k xs))).map
        (fun z => ⌊(m : ℝ)*z⌋₊)).sum : Nat) ≤
      ((measurements none (price k xs p) 0 [] cs).map (fun z => ⌊(m : ℝ)*z⌋₊)).sum := by
    let b := fun z : ℝ => ⌊(m : ℝ)*z⌋₊
    have step := lift_writes (cs:=cs) (t:=0) ord u b p (by rw [Nat.zero_add,hold.1]) []
      (fun j hj => by rw [Nat.zero_add]; exact hold.2 j hj)
    rw [data_bill,data_bill]
    have ab : Retirement.tariff b none (price k xs p) = Descriptor.blocks b k xs p := by
      funext i f
      unfold Retirement.tariff Descriptor.blocks
      apply congrArg b
      induction f with
      | nil => rfl
      | cons x f ih =>
        rw [List.map_cons,List.sum_cons]
        change (if Fresh k (arrived xs i) x then p i x else 0) +
            (f.map (bill none (price k xs p) i f)).sum = _
        rw [ih]
        by_cases fresh : Fresh k (arrived xs i) x <;>
          simp [Descriptor.heads,fresh]
    change _ ≤ Retirement.writesFrom (Retirement.tariff b none (price k xs p)) 0 [] cs
    rw [ab]
    exact step
  have paid := floor_compare (nonneg_list (cs:=cs) (t:=0) nn (by rw [Nat.zero_add,hold.1]) []
    (fun j hj => by rw [Nat.zero_add]; exact hold.2 j hj)) aux
  rw [volume,volume] at paid
  exact add_le_add paid (Nat.cast_le.mpr (shorter k xs cs))

theorem five (nn : Nonneg k xs p) (decay : Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs p obs) :
    ∀ cmp, Holds k xs cmp → delivered k xs p (Current.run k xs obs) ≤
        5 * invoice k xs p cmp := by
  intro cmp hold
  rw [Current.equivalent ord u,← simpler k xs p,actual u ord]
  have comp := Latest.five (falling nn decay) (feasible nn) u ord (Current.accurate ok)
  exact (comp.2 _ (covers ord u hold)).trans
    (mul_le_mul_of_nonneg_left (real_transfer ord u nn hold) (by norm_num))

#print axioms multiset
#print axioms actual
#print axioms real_transfer
#print axioms five
end
end Ticket.LSM.Resident
