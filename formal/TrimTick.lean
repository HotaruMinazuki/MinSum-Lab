import Trim

/-! A disappearing unit can reduce the financing of one pending wake.
The reserve equals the current total weight, including units that are not
used for any wake. It is never replenished by a price decrease. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

variable {m : Model} {h : Log} {t : Nat} {ps : List Pool} {w : Nat → Nat}

@[simp] theorem fs_cut (w : Nat → Nat) (ps : List Pool) :
    fs (cut w ps) = (fs ps).map (trim w) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change fs (revise w p :: cut w ps) = _
    rw [fs_cons,fs_cons,ih,List.map_cons,List.map_append]
    rfl

@[simp] theorem output_cut (w : Nat → Nat) (ps : List Pool) :
    output (fs (cut w ps)) = output (fs ps) := by
  simp [output,Function.comp_def,trim]

@[simp] theorem ids_cut (w : Nat → Nat) (ps : List Pool) :
    ids (fs (cut w ps)) = ids (fs ps) := by
  rw [fs_cut]
  generalize fs ps = boxes
  induction boxes <;> simp [*,trim]

theorem rent_cut (w : Nat → Nat) (ps : List Pool) (t : Nat) :
    rent t (fs (cut w ps)) = rent t (fs ps) := by
  rw [fs_cut]
  generalize fs ps = boxes
  induction boxes <;> simp [*,trim]

def Positive (m : Model) := ∀ i, i < m.horizon → ∀ x, m.born x ≤ i → 0 < m.price i x
def Here (m : Model) (t : Nat) (ps : List Pool) := ∀ x ∈ ids (fs ps), m.born x ≤ t
def reserve (m : Model) (t : Nat) (ps : List Pool) := total (m.price t) (ids (fs ps))

theorem down (ok : OK m h t ps) (next : t+1 < m.horizon)
    (past : Here m t ps) (nd : (ids (fs ps)).Nodup) :
    extras (cut (m.price (t+1)) ps) + reserve m (t+1) ps ≤ extras ps + reserve m t ps := by
  induction ps with
  | nil => simp [extras,reserve,cut]
  | cons p ps ih =>
    have good := ok p List.mem_cons_self
    simp only [Here,fs_cons,ids_cons,ids_add] at nd past
    have pair := List.pairwise_append.mp nd
    have tail := (List.pairwise_append.mp pair.2.1).2.1
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      (fun x hx => past x (List.mem_append_right _ (List.mem_append_right _ hx))) tail
    have left : ∀ x ∈ p.root.ids, m.price (t+1) x ≤ m.price t x :=
      fun x hx => m.falling (past x (List.mem_append_left _ hx)) (Nat.le_succ t) next
    have less : total (m.price (t+1)) (ids p.rest) ≤ total (m.price t) (ids p.rest) :=
      total_mono (fun x hx => m.falling
        (past x (List.mem_append_right _ (List.mem_append_left _ hx))) (Nat.le_succ t) next)
    have budget := charge (m.price (t+1)) p.root.jobs p.wake
    rw [← good.root.pure.tally,← thin_amount good.root.pure pair.1 left] at budget
    change extras (revise (m.price (t+1)) p :: cut _ ps) + _ ≤ _
    simp only [reserve,fs_cons,ids_cons,ids_add,total_join,extras_cons,revise,trim] at rest ⊢
    omega

theorem file_unique {boxes : List Box} {f : Box}
    (nd : (ids boxes).Nodup) (hf : f ∈ boxes) : f.ids.Nodup := by
  induction boxes with
  | nil => contradiction
  | cons g gs ih =>
    rw [ids_cons] at nd
    rcases List.mem_cons.mp hf with rfl|tail
    · exact (List.pairwise_append.mp nd).1
    · exact ih (List.pairwise_append.mp nd).2.1 tail

theorem revise_ok (ok : OK m h t ps) (next : t+1 < m.horizon)
    (past : Here m t ps) (nd : (ids (fs ps)).Nodup) (late : After t ps)
    (pos : Positive m) : OK m h (t+1) (cut (m.price (t+1)) ps) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have good := ok p hp
  refine ⟨late p hp,?_,?_⟩
  · intro f hf
    change f ∈ p.files.map (trim (m.price (t+1))) at hf
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hf
    have hfile : f ∈ fs ps := List.mem_flatMap.mpr ⟨p,hp,mem⟩
    have old := good.all f mem
    have ndF := file_unique nd hfile
    have arrived : ∀ x ∈ f.ids, m.born x ≤ t := fun x hx => past x (ids_mem hfile hx)
    have pure := thin_pure old.pure ndF
      (fun x hx => m.falling (arrived x hx) (Nat.le_succ _) next)
    refine ⟨old.low,old.upto,?_,pure,?_⟩
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ old.not_empty
      have pay := Nat.lt_of_lt_of_le (pos _ next x (by have := arrived x hx; omega))
        (total_mem (m.price (t+1)) hx)
      rw [pure.tally] at pay
      exact pay
    · intro u hu
      exact Nat.le_trans (thin_before _ _ _) (old.fits _ (by omega))
  · have enough := good.funds
    simp only [Pool.cap,revise,trim] at enough ⊢
    omega

theorem elapsed (ok : OK m h t ps) (late : After t ps) :
    (fs ps).length + phi (t+1) ps = phi t ps := by
  have due : ∀ f ∈ fs ps, t < f.due := by
    intro f hf
    obtain ⟨p,hp,_,a⟩ := ok.boxes f hf
    exact Nat.lt_of_lt_of_le (late p hp) a.low
  have eq := rent_step due
  unfold phi
  omega

#print axioms down
#print axioms revise_ok
#print axioms elapsed
end Ticket.Threshold.Changing
