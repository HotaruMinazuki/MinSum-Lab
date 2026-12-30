import CurrentQuote

/-! Count current heads with a membership lookup for each virtual ID.
Old keys, old timestamps and old payloads are not consulted. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Dyadic Descriptor Surface

abbrev Handle := Descriptor.File

def Complete (k : Schema) (u : IDs) (m : Cached.Table) :=
  ∀ x, m.contains x = true ↔ x ∈ u ∧ Fresh k u x

def total (m : Cached.Table) (H : IDs) := (H.filter m.contains).length

structure Counted where
  file : Handle
  live : Nat
deriving Repr

def countAll (m : Cached.Table) (ds : List Handle) :=
  ds.map (fun d => Counted.mk d (total m d.members))

def sameRows (H : IDs) (n : Nat) (a : Counted) :=
  picked a.file.members H && decide (a.live = a.file.stored ∧ a.file.stored = n)

def takes (H : IDs) (a : Counted) :=
  picked a.file.members H && decide (a.live ≠ 0)

def choose (ds : List Handle) (stats : List Counted) (H : IDs) (n : Nat) :=
  match ds.find? (known H) with
  | some d => some d
  | none => (stats.find? (sameRows H n)).map Counted.file

def readFiles (stats : List Counted) (H : IDs) :=
  (stats.filter (takes H)).map Counted.file

def recorded (ds : List Handle) (H : IDs) (n : Nat) : Handle :=
  match ds.find? (known H) with
  | some d => ⟨H,d.stored⟩
  | none => ⟨H,n⟩

def Inside (ds : List Handle) (u : IDs) := ∀ d ∈ ds, d.members ⊆ u

theorem Complete.count {k : Schema} {u : IDs} {m : Cached.Table}
    (ok : Complete k u m) {H : IDs} (sub : H ⊆ u) :
    total m H = (heads k u H).length := by
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simp only [ok x,sub hx,true_and,decide_eq_true_eq]

theorem Complete.alive {k : Schema} {u : IDs} {m : Cached.Table}
    (ok : Complete k u m) {H : IDs} (sub : H ⊆ u) :
    decide (total m H ≠ 0) = alive k u H := by
  rw [ok.count sub,Descriptor.alive]
  simp

theorem find_same {α : Type} {p q : α → Bool} {as : List α}
    (eq : ∀ a ∈ as, p a = q a) : as.find? p = as.find? q := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨same,tail⟩ := List.forall_mem_cons.mp eq
    simp only [List.find?_cons,same,ih tail]

section
variable {k : Schema} {u H : IDs} {m : Cached.Table} {ds : List Handle}
    (ok : Complete k u m) (inside : Inside ds u) (sub : H ⊆ u)
include ok

include sub inside in
theorem Complete.choose :
    choose ds (countAll m ds) H (total m H) = keeper k u ds H := by
  rw [Current.choose,keeper]
  cases ds.find? (known H) with
  | some d => rfl
  | none =>
    simp only [countAll,List.find?_map,Option.map_map,Function.comp_def]
    have f := find_same (as:=ds)
      (p:=fun d => sameRows H (total m H) ⟨d,total m d.members⟩) (q:=fits k u H) (by
        intro d hd
        simp only [sameRows,fits,ok.count sub,ok.count (inside _ hd)])
    rw [f]
    cases ds.find? (fits k u H) <;> rfl

include inside in
theorem Complete.read :
    readFiles (countAll m ds) H = inputs k u ds H := by
  simp only [readFiles,countAll,List.filter_map,List.map_map,Function.comp_def,inputs]
  have eq : ds.filter (fun d => takes H ⟨d,total m d.members⟩) =
      ds.filter (source k u H) := by
    apply List.filter_congr
    intro d hd
    simp only [takes,source,ok.alive (inside _ hd)]
  rw [eq]
  exact List.map_id _

include sub in
theorem Complete.recorded :
    recorded ds H (total m H) = nextFile k u ds H := by
  rw [Current.recorded,nextFile,ok.count sub]
  cases ds.find? (known H) <;> rfl
end

#print axioms Complete.count
#print axioms Complete.choose
#print axioms Complete.read
#print axioms Complete.recorded
end Ticket.LSM.Current
