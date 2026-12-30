import DescriptorSelect

/-! Exact build and reuse decisions directly on virtual files. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

def table (k : Schema) (r : List Slot) := r.map (ofSlot k)

def known (H : IDs) (d : File) :=
  picked d.members H && decide (d.members.length = H.length)

def nextFile (k : Schema) (u : IDs) (ds : List File) (H : IDs) : File :=
  match ds.find? (known H) with
  | some d => ⟨H,d.stored⟩
  | none => ⟨H,(heads k u H).length⟩

def next (k : Schema) (u : IDs) (ds : List File) (V : Path.Frame) :=
  V.map (nextFile k u ds)

def write (k : Schema) (u : IDs) (ds : List File) (H : IDs) : Bool :=
  alive k u H && (ds.find? (known H)).isNone && !(ds.any (fits k u H))

def builds (k : Schema) (u : IDs) (ds : List File) (V : Path.Frame) :=
  V.filter (write k u ds)

def active (k : Schema) (u : IDs) (ds : List File) :=
  ds.filter (fun d => alive k u d.members)

def inputs (k : Schema) (u : IDs) (ds : List File) (H : IDs) :=
  ds.filter (source k u H)

structure Ready (k : Schema) (xs : List IDs) (i : Nat) (r : List Slot) (V : Path.Frame) :
    Prop where
  ordered : Ordered k xs
  unique : Raw.valid xs
  inside : i < xs.length
  stored : Stored k xs i r
  previous : (virtual r).flatten.Nodup
  old : ∀ a ∈ r, Intact a.shadow V
  partition : V.flatten.Nodup
  nonempty : ∀ H ∈ V, H ≠ []
  contains : ∀ H ∈ V, H ⊆ arrived xs i

theorem find_congr {p q : Slot → Bool} {r : List Slot}
    (eq : ∀ a ∈ r, p a = q a) : r.find? p = r.find? q := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨same,tail⟩ := List.forall_mem_cons.mp eq
    simp only [List.find?_cons,same,ih tail]

section
variable {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot} {V : Path.Frame}
    (ok : Ready k xs i r V) {H : IDs} (hH : H ∈ V)
include ok hH

theorem Ready.known_iff {a : Slot} (ha : a ∈ r) :
    known H (ofSlot k a) = true ↔ Path.Same H a.shadow := by
  have prev := sub_of_member ok.previous (List.mem_map_of_mem (f:=Slot.shadow) ha)
  have now := sub_of_member ok.partition hH
  simp only [known,ofSlot,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨pick,size⟩
    exact (same_by_count prev now (picked_all ok.partition (ok.old a ha) hH pick) size).symm
  · intro same
    have nonempty := ok.nonempty H hH
    obtain ⟨x,xH⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨(picked_iff ok.partition (ok.old a ha) hH).mpr ⟨x,same.1 x xH,xH⟩,
      (perm_of_same prev now same.symm).length_eq⟩

theorem Ready.find :
    (table k r).find? (known H) = (prior r H).map (ofSlot k) := by
  rw [table,List.find?_map,prior]
  apply congrArg (Option.map (ofSlot k))
  apply find_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,ok.known_iff hH ha]

theorem Ready.next_file :
    nextFile k (arrived xs i) (table k r) H =
      ofSlot k (attach k (arrived xs i) r H) := by
  rw [nextFile,ok.find hH]
  cases hp : prior r H with
  | some a => simp only [hp,attach,ofSlot,Option.map]
  | none =>
    have nd : (payload k (frozen k (arrived xs i) H)).Nodup :=
      List.Pairwise.filter _ (List.Pairwise.filter _ (arrived_nd ok.unique i))
    have perm := perm_of_same nd (List.Pairwise.filter _ (sub_of_member ok.partition hH))
      (frozen_rows ok.ordered (arrived_sub xs i) (ok.contains _ hH))
    simp only [hp,attach,ofSlot,Option.map,perm.length_eq,heads]

omit hH in
theorem Ready.next_table :
    next k (arrived xs i) (table k r) V = table k (evolve k (arrived xs i) r V) := by
  unfold next table evolve
  rw [List.map_map]
  exact List.map_congr_left (fun _ h => ok.next_file h)

theorem Ready.any (live : alive k (arrived xs i) H = true) :
    (table k r).any (fits k (arrived xs i) H) = true ↔
      Path.Seen (frozen k (arrived xs i) H) (display r) := by
  have image := (alive_image (ok.contains _ hH)).mp live
  have same : ∀ a ∈ r, fits k (arrived xs i) H (ofSlot k a) = true ↔
      Path.Same a.surface (frozen k (arrived xs i) H) := by
    intro a ha
    exact fits_iff ok.ordered ok.unique ok.inside (a:=a) (ok.stored _ ha)
      (sub_of_member ok.previous (List.mem_map_of_mem ha)) (ok.old _ ha)
      ok.partition hH (ok.contains _ hH) (of_decide_eq_true live)
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d,hd,fit⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have eq := (same _ ha).mp fit
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ image
    have mem := eq.2 x hx
    have nonempty : a.surface ≠ [] := by intro empty; rw [empty] at mem; contradiction
    obtain ⟨f,hf,old⟩ := clean_seen (c:=r.map Slot.surface) (List.mem_map_of_mem ha) nonempty
    exact ⟨f,hf,eq.symm.trans old⟩
  · rintro ⟨g,hg,eq⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
    exact ⟨_,List.mem_map_of_mem ha,(same _ ha).mpr eq.symm⟩

theorem Ready.write_iff :
    write k (arrived xs i) (table k r) H = true ↔
    (attach k (arrived xs i) r H).surface ≠ [] ∧
      ¬Path.Seen (attach k (arrived xs i) r H).surface (display r) := by
  rw [write,ok.find hH]
  cases priorEq : prior r H with
  | some a =>
    simp only [attach,priorEq,Option.map,Option.isNone_some,Bool.and_false,Bool.false_and,
      Bool.false_eq_true,false_iff]
    rintro ⟨ne,notseen⟩
    exact notseen (clean_seen (List.mem_map_of_mem (prior_some priorEq).1) ne)
  | none =>
    simp only [attach,priorEq,Option.map,Option.isNone_none,Bool.and_true,Bool.and_eq_true,
      Bool.not_eq_true']
    rw [← alive_image (ok.contains _ hH)]
    constructor
    · rintro ⟨live,none⟩
      exact ⟨live,fun seen => Bool.false_ne_true (none.symm.trans ((ok.any hH live).mpr seen))⟩
    · rintro ⟨live,none⟩
      exact ⟨live,Bool.eq_false_iff.mpr (fun seen => none ((ok.any hH live).mp seen))⟩

theorem Ready.image (create : write k (arrived xs i) (table k r) H = true) :
    (attach k (arrived xs i) r H).surface = frozen k (arrived xs i) H := by
  rw [write,ok.find hH] at create
  cases priorEq : prior r H with
  | some a => simp [priorEq] at create
  | none => simp [attach,priorEq]

omit hH in
theorem Ready.builds_eq :
    (builds k (arrived xs i) (table k r) V).map (frozen k (arrived xs i)) =
      Path.New (display r) (display (evolve k (arrived xs i) r V)) := by
  have current := store ok.stored ok.contains
  have nd : (virtual (evolve k (arrived xs i) r V)).flatten.Nodup :=
    by rw [shadow_eq]; exact ok.partition
  rw [Path.New,clean_eq ok.ordered current nd,List.filter_filter,evolve,
    List.map_map,List.filter_map,builds]
  have filterEq : V.filter (write k (arrived xs i) (table k r)) = V.filter
      ((fun a => decide (¬Path.Seen a (display r)) && decide (a ≠ [])) ∘
        (Slot.surface ∘ attach k (arrived xs i) r)) := by
    apply List.filter_congr
    intro G hG
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]
    rw [and_comm]
    exact ok.write_iff hG
  rw [← filterEq]
  apply List.map_congr_left
  intro G h
  obtain ⟨hG,create⟩ := List.mem_filter.mp h
  exact (ok.image hG create).symm
end

#print axioms Ready.known_iff
#print axioms Ready.find
#print axioms Ready.next_table
#print axioms Ready.write_iff
#print axioms Ready.builds_eq
end Ticket.LSM.Descriptor
