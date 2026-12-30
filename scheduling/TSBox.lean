import TSData

namespace Ticket.Threshold
open Machine

structure Box where
  ids : IDs
  jobs : Log
  due : Nat
deriving DecidableEq

structure Pool where
  root : Box
  rest : List Box
  wake : Nat
  bonus : Nat
deriving DecidableEq

def Pool.files (p : Pool) := p.root :: p.rest
def Pool.cap (p : Pool) := p.root.due
def fs (ps : List Pool) := ps.flatMap Pool.files
def ids (xs : List Box) := xs.flatMap Box.ids
def jobs (xs : List Box) := xs.flatMap Box.jobs
def output (xs : List Box) := xs.map Box.ids
def rent (s : Nat) (xs : List Box) := total (fun f => f.due-s) xs
def extras (ps : List Pool) := total Pool.bonus ps
def phi (t : Nat) (ps : List Pool) := rent t (fs ps) + extras ps
def fee (pay : IDs → Nat) (xs : List Box) := total (fun f => pay f.ids) xs

@[simp] theorem fs_nil : fs [] = [] := rfl
@[simp] theorem fs_cons (p : Pool) (ps : List Pool) :
    fs (p::ps) = p.root :: (p.rest ++ fs ps) := rfl
@[simp] theorem fs_add (ps qs : List Pool) :
    fs (ps++qs)=fs ps++fs qs := by simp [fs]
@[simp] theorem ids_nil : ids [] = [] := rfl
@[simp] theorem ids_cons (f : Box) (xs : List Box) :
    ids (f::xs)=f.ids++ids xs := rfl
@[simp] theorem ids_add (xs ys : List Box) :
    ids (xs++ys)=ids xs++ids ys := by simp [ids]
@[simp] theorem jobs_nil : jobs [] = [] := rfl
@[simp] theorem jobs_cons (f : Box) (xs : List Box) :
    jobs (f::xs)=f.jobs++jobs xs := rfl
@[simp] theorem jobs_add (xs ys : List Box) :
    jobs (xs++ys)=jobs xs++jobs ys := by simp [jobs]
@[simp] theorem rent_nil (s : Nat) : rent s [] = 0 := rfl
@[simp] theorem rent_cons (s : Nat) (f : Box) (xs : List Box) :
    rent s (f::xs)=f.due-s+rent s xs := rfl
@[simp] theorem rent_add (s : Nat) (xs ys : List Box) :
    rent s (xs++ys)=rent s xs+rent s ys := total_join _ _ _
@[simp] theorem extras_nil : extras [] = 0 := rfl
@[simp] theorem extras_cons (p : Pool) (ps : List Pool) :
    extras (p::ps)=p.bonus+extras ps := rfl
@[simp] theorem extras_add (ps qs : List Pool) :
    extras (ps++qs)=extras ps+extras qs := total_join _ _ _
@[simp] theorem fee_nil (pay : IDs → Nat) : fee pay [] = 0 := rfl
@[simp] theorem fee_cons (pay : IDs → Nat) (f : Box) (xs : List Box) :
    fee pay (f::xs)=pay f.ids + fee pay xs := rfl
@[simp] theorem fee_add (pay : IDs → Nat) (xs ys : List Box) :
    fee pay (xs++ys)=fee pay xs+fee pay ys := total_join _ _ _

theorem stats_perm {xs ys : List Box} (p : xs.Perm ys) (s : Nat) :
    (ids xs).Perm (ids ys) ∧ xs.length=ys.length ∧
    (jobs xs).Perm (jobs ys) ∧ rent s xs=rent s ys ∧
    ∀ pay, fee pay xs=fee pay ys :=
  ⟨p.flatMap_right _,p.length_eq,p.flatMap_right _,total_perm _ p,
    fun _ => total_perm _ p⟩

theorem rent_step {t : Nat} {xs : List Box} (high : ∀ f ∈ xs, t < f.due) :
    xs.length+rent (t+1) xs=rent t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp high
    have e := ih b
    rw [List.length_cons,rent_cons,rent_cons]
    omega

def Static (m : Model) := ∀ i j, m.price i = m.price j

structure BoxOK (m : Model) (h : Log) (t lo cap : Nat) (f : Box) : Prop where
  low : lo ≤ f.due
  upto : f.due ≤ cap
  positive : 0 < f.jobs.length
  pure : Pure m h t cap f.ids f.jobs
  fits : Room t f.due f.jobs

structure PoolOK (m : Model) (h : Log) (t : Nat) (p : Pool) : Prop where
  wake : t ≤ p.wake
  all : ∀ f ∈ p.files, BoxOK m h t p.wake p.cap f
  funds : p.cap-p.wake ≤ p.bonus + (done p.wake p.root.jobs).length

def OK (m : Model) (h : Log) (t : Nat) (ps : List Pool) :=
  ∀ p ∈ ps, PoolOK m h t p

def After (t : Nat) (ps : List Pool) := ∀ p ∈ ps, t < p.wake

variable {m : Model} {h : Log} {t lo cap : Nat} {f : Box}
  {xs : List Box} {p : Pool} {ps : List Pool}

theorem BoxOK.weaken {l c : Nat} (old : BoxOK m h t lo cap f)
    (less : l ≤ lo) (more : cap ≤ c) : BoxOK m h t l c f :=
  ⟨Nat.le_trans less old.low,Nat.le_trans old.upto more,old.positive,
   old.pure.weaken more,old.fits⟩

theorem BoxOK.not_empty (ok : BoxOK m h t lo cap f) : f.ids ≠ [] := by
  intro empty
  have e := ok.pure.tally
  rw [empty,total_nil] at e
  have pos := ok.positive
  omega

theorem PoolOK.root (ok : PoolOK m h t p) : BoxOK m h t p.wake p.cap p.root :=
  ok.all _ List.mem_cons_self

theorem PoolOK.window (ok : PoolOK m h t p) :
    t ≤ p.wake ∧ p.wake ≤ p.cap := ⟨ok.wake,ok.root.low⟩

theorem OK.boxes (ok : OK m h t ps) :
    ∀ f ∈ fs ps, ∃ p ∈ ps, f ∈ p.files ∧ BoxOK m h t p.wake p.cap f := by
  intro f hf
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hf
  exact ⟨p,hp,mem,(ok p hp).all f mem⟩

theorem pure_all (valid : ∀ f ∈ xs, Pure m h t cap f.ids f.jobs)
    (nd : (ids xs).Nodup) : Pure m h t cap (ids xs) (jobs xs) := by
  induction xs with
  | nil => exact Pure.empty _ _ _ _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp valid
    exact a.join (ih b (List.pairwise_append.mp nd).2.1) nd

theorem distinct_all (ok : OK m h t ps) (nd : (ids (fs ps)).Nodup) :
    Distinct (jobs (fs ps)) := by
  have all : ∀ f ∈ fs ps, Pure m h t (total Pool.cap ps) f.ids f.jobs := by
    intro f hf
    obtain ⟨p,hp,_,a⟩ := ok.boxes f hf
    exact a.pure.weaken (total_mem _ hp)
  exact (pure_all all nd).separate

theorem OK.extend {z : Log} (ok : OK m h t ps) (nd : (ids (fs ps)).Nodup)
    (present : ∀ a ∈ z, a ∈ jobs (fs ps))
    (fenced : ∀ a ∈ z, ∀ p ∈ ps, a.tick < p.cap) :
    OK m (h++z) t ps := by
  have distinct := distinct_all ok nd
  intro p hp
  have base := ok p hp
  refine ⟨base.wake,?_,base.funds⟩
  intro g hg
  have yes := base.all g hg
  refine ⟨yes.low,yes.upto,yes.positive,?_,yes.fits⟩
  refine ⟨yes.pure.tally,yes.pure.separate,yes.pure.member,?_,?_⟩
  · intro a ha b hb eq
    rcases List.mem_append.mp hb with old|new
    · exact yes.pure.earlier a ha b old eq
    · have ag : g ∈ fs ps := List.mem_flatMap.mpr ⟨p,hp,hg⟩
      have ax : a ∈ jobs (fs ps) := List.mem_flatMap.mpr ⟨g,ag,ha⟩
      have same := unique_tag distinct (present b new) ax eq
      rw [same]
      exact Nat.le_refl _
  · intro a ha b hb birth
    rcases List.mem_append.mp hb with old|new
    · exact yes.pure.guard a ha b old birth
    · exact fenced b new p hp

theorem OK.tick (ok : OK m h t ps) (fixed : Static m) (later : After t ps) :
    OK m h (t+1) ps ∧ (fs ps).length+phi (t+1) ps=phi t ps := by
  constructor
  · intro p hp
    have old := ok p hp
    refine ⟨later p hp,?_,old.funds⟩
    intro f hf
    have a := old.all f hf
    refine ⟨a.low,a.upto,a.positive,?_,a.fits.later (by omega) (by omega)⟩
    refine ⟨?_,a.pure.separate,?_,a.pure.earlier,a.pure.guard⟩
    · rw [fixed (t+1) t,a.pure.tally]
    · intro b hb
      obtain ⟨x,w,e⟩ := a.pure.member b hb
      rw [fixed (t+1) t]
      exact ⟨x,w,by omega⟩
  · have due : ∀ f ∈ fs ps, t < f.due := by
      intro f hf
      obtain ⟨p,hp,_,a⟩ := ok.boxes f hf
      exact Nat.lt_of_lt_of_le (later p hp) a.low
    have eq := rent_step due
    unfold phi
    omega

def Booked (price : Nat → Nat) (before after : List Box) (w : Nat) :=
  ∀ pay : IDs → Nat, (∀ xs, pay xs ≤ total price xs) →
    fee pay after ≤ fee pay before+w

theorem Booked.chain {price : Nat → Nat} {a b c : List Box} {u v : Nat}
    (x : Booked price a b u) (y : Booked price b c v) :
    Booked price a c (u+v) := by
  intro pay le
  have hx := x pay le
  have hy := y pay le
  omega

def newFee (price : Nat → Nat) (frame : Path.Frame) (k : IDs) :=
  if Path.Seen k frame then 0 else total price k

theorem actual_fee (price : Nat → Nat) (frame : Path.Frame) (xs : List Box) :
    fee (newFee price frame) xs = total (total price) (Path.New frame (output xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases billed : Path.Seen x.ids frame
    · simp [output,Path.New,newFee,billed] at ih ⊢
      exact ih
    · simp [output,Path.New,newFee,billed] at ih ⊢
      exact ih

theorem Booked.cost {before after : List Box} {w : Nat}
    (ok : Booked (m.price t) before after w) :
    Path.charge m 1 t (output before) (output after) ≤ w+after.length := by
  have invoice := ok (newFee (m.price t) (output before)) (by
    intro v
    unfold newFee
    split <;> omega)
  have zero : fee (newFee (m.price t) (output before)) before=0 := by
    apply Path.sum_zero
    intro x hx
    have seen : Path.Seen x.ids (output before) :=
      ⟨x.ids,List.mem_map.mpr ⟨x,hx,rfl⟩,Path.Same.refl _⟩
    simp [newFee,seen]
  rw [zero,actual_fee] at invoice
  simp only [Path.charge,Path.filePrice,total,Nat.mul_one,output,List.length_map,
    Nat.zero_add] at invoice ⊢
  have eq : Path.filePrice m 1 t = total (m.price t) := by
    funext x
    simp [Path.filePrice,total]
  rw [eq]
  exact Nat.add_le_add_right invoice _

#print axioms OK.extend
#print axioms OK.tick
#print axioms Booked.cost
end Ticket.Threshold
