import DescriptorView

/-! Pointer reuse, including a changed virtual file whose surviving
data is exactly the old payload. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

def keeper (k : Schema) (u : IDs) (ds : List File) (H : IDs) :=
  match ds.find? (known H) with
  | some d => some d
  | none => ds.find? (fits k u H)

theorem keeper_none {k : Schema} {u H : IDs} {ds : List File}
    (live : alive k u H = true) :
    keeper k u ds H = none ↔ write k u ds H = true := by
  rw [keeper,write,live]
  cases ds.find? (known H) with
  | some d => simp
  | none => simp [List.find?_eq_none,List.any_eq_false]

def Bound (k : Schema) (d : File) (f : IDs) :=
  d.stored = (payload k f).length ∧ payload k f ⊆ d.members

theorem Bound.unique {k : Schema} {D : List File} {d e : File} {f : IDs}
    (nd : (D.map File.members).flatten.Nodup)
    (hd : d ∈ D) (he : e ∈ D) (ne : f ≠ []) (td : Bound k d f) (te : Bound k e f) :
    d = e := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (payload_nonempty (k:=k) ne)
  have eq := intersect nd (List.mem_map_of_mem (f:=File.members) hd)
    (List.mem_map_of_mem he) (td.2 hx) (te.2 hx)
  have same := td.1.trans te.1.symm
  cases d; cases e; congr

section
variable {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot} {V : Path.Frame}
    (ok : Ready k xs i r V) {H : IDs} (hH : H ∈ V)
include ok hH

theorem Ready.reused (live : alive k (arrived xs i) H = true) {d : File}
    (pointer : keeper k (arrived xs i) (table k r) H = some d) :
    ∃ a ∈ r, d = ofSlot k a ∧
      Path.Same a.surface (attach k (arrived xs i) r H).surface := by
  rw [keeper,ok.find hH] at pointer
  cases priorEq : prior r H with
  | some a =>
    simp only [priorEq,Option.map,Option.some.injEq] at pointer
    exact ⟨a,(prior_some priorEq).1,pointer.symm,by simp only [attach,priorEq]; exact Path.Same.refl _⟩
  | none =>
    simp only [priorEq,Option.map] at pointer
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pointer)
    refine ⟨a,ha,rfl,?_⟩
    simp only [attach,priorEq]
    exact (fits_iff ok.ordered ok.unique ok.inside (a:=a) (ok.stored _ ha)
      (sub_of_member ok.previous (List.mem_map_of_mem ha)) (ok.old _ ha)
      ok.partition hH (ok.contains _ hH) (of_decide_eq_true live)).mp (List.find?_some pointer)

theorem Ready.current (live : alive k (arrived xs i) H = true) :
    let f := (attach k (arrived xs i) r H).surface
    f ∈ Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V)) ∧
      Bound k (nextFile k (arrived xs i) (table k r) H) f := by
  let now := evolve k (arrived xs i) r V
  let x := attach k (arrived xs i) r H
  have inside : x ∈ now := List.mem_map_of_mem hH
  have nd : (virtual now).flatten.Nodup := by rw [shadow_eq]; exact ok.partition
  have st := store ok.stored ok.contains
  rw [ok.next_file hH]
  constructor
  · change x.surface ∈ Discard.prune k (xs.take (i+1)).flatten (display now)
    rw [visible_eq (i:=i+1) ok.ordered st nd]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨inside,live⟩)
  · exact ⟨rfl,in_shadow ok.ordered st inside⟩

theorem Ready.kept (live : alive k (arrived xs i) H = true) {d : File}
    (pointer : keeper k (arrived xs i) (table k r) H = some d) :
    let prior := Discard.prune k (xs.take i).flatten (display r)
    let now := Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V))
    d ∈ active k (xs.take i).flatten (table k r) ∧
    ∃ f ∈ prior, Bound k d f ∧ ∃ g ∈ now,
      Bound k (nextFile k (arrived xs i) (table k r) H) g ∧ Path.Same f g := by
  obtain ⟨a,ha,rfl,same⟩ := ok.reused hH live pointer
  obtain ⟨member,bound⟩ := ok.current hH live
  obtain ⟨_,x,_,mem,fx⟩ := Discard.mem.mp member
  have old : Old k xs i a := ok.stored _ ha
  have current : alive k (arrived xs i) a.shadow = true := by
    rw [old.useful ok.ordered,Discard.useful,decide_eq_true_eq]
    have here := same.2 x mem
    have thenX := old.member here
    rw [← Fractional.arrived_step ok.inside] at fx ⊢
    exact ⟨x,List.mem_append_left _ thenX,here,fx⟩
  have present : a ∈ surviving k (xs.take i).flatten r :=
    List.mem_filter.mpr ⟨ha,old.was_live current⟩
  refine ⟨?_,a.surface,?_,⟨rfl,in_shadow ok.ordered ok.stored ha⟩,_,member,bound,same⟩
  · rw [active_eq]
    exact List.mem_map_of_mem present
  · rw [visible_eq ok.ordered ok.stored ok.previous]
    exact List.mem_map_of_mem present
end

#print axioms keeper_none
#print axioms Ready.reused
#print axioms Ready.current
#print axioms Ready.kept
end Ticket.LSM.Descriptor
