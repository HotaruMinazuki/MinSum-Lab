import TSHost

/-! Assign free old records to one selected output file. Timers, jobs
    and the residual potential are left unchanged by that assignment. -/
namespace Ticket.Threshold
open Machine

def label (k : Box) (zs : IDs) (f : Box) :=
  if f=k then {f with ids:=zs++f.ids} else f

def amend (k : Box) (zs : IDs) (p : Pool) : Pool :=
  {p with root:=label k zs p.root, rest:=p.rest.map (label k zs)}

def sealing (k : Box) (zs : IDs) (ps : List Pool) := ps.map (amend k zs)

variable {m : Model} {t lo cap : Nat} {h : Log} {k f : Box}
  {xs : List Box} {ps : List Pool} {zs : IDs}

@[simp] theorem label_jobs (k : Box) (zs : IDs) (f : Box) :
    (label k zs f).jobs=f.jobs := by by_cases yes : f=k <;> simp [label,yes]

@[simp] theorem label_due (k : Box) (zs : IDs) (f : Box) :
    (label k zs f).due=f.due := by by_cases yes : f=k <;> simp [label,yes]

@[simp] theorem fs_sealing (k : Box) (zs : IDs) (ps : List Pool) :
    fs (sealing k zs ps) = (fs ps).map (label k zs) := by
  simp [sealing,fs,List.flatMap_map,List.map_flatMap,Pool.files,amend]

@[simp] theorem phi_sealing (k : Box) (zs : IDs) (ps : List Pool) (t : Nat) :
    phi t (sealing k zs ps) = phi t ps := by
  have rate : ∀ xs, rent t (xs.map (label k zs))=rent t xs := by
    intro xs
    induction xs <;> simp [*]
  have aux : extras (sealing k zs ps)=extras ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change p.bonus+extras (sealing k zs ps)=p.bonus+extras ps
      rw [ih]
  simp only [phi,fs_sealing,rate,aux]

theorem BoxOK.labelled (ok : BoxOK m h t lo cap f)
    (free : total (m.price t) zs=0) (k : Box) :
    BoxOK m h t lo cap (label k zs f) := by
  unfold label
  split
  · refine ⟨ok.low,ok.upto,ok.positive,?_,ok.fits⟩
    refine ⟨?_,ok.pure.separate,?_,ok.pure.earlier,ok.pure.guard⟩
    · simp [total_join,free,ok.pure.tally]
    · intro a ha
      obtain ⟨hit,price,born⟩ := ok.pure.member _ ha
      exact ⟨List.mem_append_right _ hit,price,born⟩
  · exact ok

theorem OK.sealed (ok : OK m h t ps) (free : total (m.price t) zs=0) (k : Box) :
    OK m h t (sealing k zs ps) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have fit := ok q hq
  have bound : (amend k zs q).cap=q.cap := label_due _ _ _
  refine ⟨fit.wake,?_,?_⟩
  · intro x hx
    change x ∈ q.files.map (label k zs) at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [bound]
    exact (fit.all y hy).labelled free k
  · simpa [amend,Pool.cap] using fit.funds

theorem After.sealed (later : After t ps) (zs : IDs) (k : Box) :
    After t (sealing k zs ps) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact later q hq

theorem seal_once (nonempty : k.ids ≠ []) (nd : (ids xs).Nodup)
    (mem : k ∈ xs) :
    ∃ us vs, xs=us++k::vs ∧ k ∉ us ∧ k ∉ vs := by
  obtain ⟨us,vs,eq⟩ := List.append_of_mem mem
  subst xs
  rw [ids_add,ids_cons] at nd
  obtain ⟨_,post,left⟩ := List.pairwise_append.mp nd
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  refine ⟨us,vs,rfl,?_,?_⟩
  · intro first
    exact left x (ids_mem first hx) x (List.mem_append_left _ hx) rfl
  · intro second
    exact (List.pairwise_append.mp post).2.2 x hx x (ids_mem second hx) rfl

theorem untouched (k : Box) (zs : IDs) (xs : List Box) (absent : k ∉ xs) :
    xs.map (label k zs)=xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨different,rest⟩ := (show k≠f ∧ k∉xs by simpa using absent)
    rw [List.map_cons,ih rest]
    simp [label,Ne.symm different]

def bill (w : Nat → Nat) (prev : Path.Frame) (xs : List Box) :=
  fee (newFee w prev) xs

theorem seal_change (nonempty : k.ids ≠ []) (nd : (ids xs).Nodup)
    (mem : k ∈ xs) (prev : Path.Frame) (w : Nat → Nat)
    (free : total w zs=0) :
    let ys := xs.map (label k zs)
    (ids ys).Perm (zs++ids xs) ∧
    bill w prev ys + newFee w prev k.ids ≤ bill w prev xs + total w k.ids := by
  obtain ⟨us,vs,rfl,no,ne⟩ := seal_once nonempty nd mem
  simp only [List.map_append,List.map_cons,untouched k zs us no,untouched k zs vs ne]
  have labelled : (label k zs k).ids = zs++k.ids := by simp [label]
  constructor
  · apply List.perm_iff_count.mpr
    intro x
    simp only [ids_add,ids_cons,List.count_append,labelled]
    omega
  · have reduced : newFee w prev (zs++k.ids) ≤ total w k.ids := by
      rw [newFee,total_join,free]
      split <;> omega
    simp only [bill,fee_add,fee_cons,labelled]
    omega

#print axioms OK.sealed
#print axioms seal_change
end Ticket.Threshold
