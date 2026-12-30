import DescriptorStream

/-! A bounded-lifetime ledger indexed by active virtual file handles.
The previous ledger is discarded on each step. Old files are always
scanned at their original size, independent of later price decreases. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

abbrev Ledger := List (IDs × Nat)

def amount (entries : Ledger) (d : File) :=
  match entries.find? (fun p => decide (p.1 = d.members)) with
  | none => 0
  | some p => p.2

def due (charge : Retirement.Tariff) (i : Nat) (entries : Ledger) (h : IDs) :
    Option File → Nat
  | none => charge i h
  | some d => amount entries d

def post (charge : Retirement.Tariff) (i : Nat) (entries : Ledger) (out : Action) : Ledger :=
  out.current.map (fun p => (p.1.members,due charge i entries p.1.members p.2))

def scanned (entries : Ledger) (out : Action) :=
  (out.tasks.map (fun j => (j.read.map (amount entries)).sum)).sum

def written (charge : Retirement.Tariff) (i : Nat) (out : Action) :=
  (out.tasks.map (fun j => charge i j.target)).sum

def inputFrom (charge : Retirement.Tariff) (i : Nat) (entries : Ledger) : List Action → Nat
  | [] => 0
  | out::as => scanned entries out + inputFrom charge (i+1) (post charge i entries out) as

def writesFrom (charge : Retirement.Tariff) (i : Nat) : List Action → Nat
  | [] => 0
  | out::as => written charge i out + writesFrom charge (i+1) as

def input (charge : Retirement.Tariff) (plan : List Action) := inputFrom charge 0 [] plan
def writes (charge : Retirement.Tariff) (plan : List Action) := writesFrom charge 0 plan

def Prices (k : Schema) (xs : List IDs) (fee charge : Retirement.Tariff) :=
  ∀ i, i < xs.length → ∀ H : IDs, H.Nodup → H ⊆ arrived xs i →
    charge i H = fee i (frozen k (arrived xs i) H)

def Tracks (k : Schema) (v : IDs) (r : List Slot) (old : Retirement.Balance) (entries : Ledger) :=
  ∀ a ∈ r, alive k v a.shadow = true → amount entries (ofSlot k a) = old a.surface

theorem post_length (charge : Retirement.Tariff) (i : Nat) (entries : Ledger) (out : Action) :
    (post charge i entries out).length = out.files.length := by
  simp only [post,Action.files,List.length_map]

theorem price_perm {k : Schema} {xs : List IDs} {i : Nat} {H : IDs}
    (ord : Ordered k xs) (u : Raw.valid xs)
    (nd : H.Nodup) (sub : H ⊆ arrived xs i) :
    (payload k (frozen k (arrived xs i) H)).Perm (heads k (arrived xs i) H) :=
  perm_of_same (List.Pairwise.filter _ (List.Pairwise.filter _ (arrived_nd u i)))
    (List.Pairwise.filter _ nd) (frozen_rows ord (arrived_sub xs i) sub)

theorem amount_map {V : Path.Frame} {d : File} (f : IDs → Nat) (here : d.members ∈ V) :
    amount (V.map (fun H => (H,f H))) d = f d.members := by
  rw [amount]
  cases hit : (V.map (fun H => (H,f H))).find? (fun p => decide (p.1 = d.members)) with
  | none =>
    have absent := List.find?_eq_none.mp hit
    exact False.elim (absent _ (List.mem_map_of_mem here) (decide_eq_true rfl))
  | some p =>
    have eq : p.1 = d.members := of_decide_eq_true (List.find?_some (p:=fun p : IDs × Nat => decide (p.1 = d.members)) hit)
    obtain ⟨H,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    exact congrArg f eq

theorem posted {k : Schema} {u fresh : IDs} {ds : List File} {V : Path.Frame}
    (charge : Retirement.Tariff) (i : Nat) (entries : Ledger)
    {d : File} (mem : d.members ∈ V) (live : alive k u d.members = true) :
    amount (post charge i entries (action k u ds fresh V)) d =
      due charge i entries d.members (keeper k u ds d.members) := by
  simp only [post,action,List.map_map,Function.comp_def,next_members]
  exact amount_map (V:=V.filter (alive k u))
    (fun H => due charge i entries H (keeper k u ds H)) (List.mem_filter.mpr ⟨mem,live⟩)

section
variable {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot} {V : Path.Frame}
    (ok : Ready k xs i r V) {old : Retirement.Balance} {entries : Ledger}
    (track : Tracks k (xs.take i).flatten r old entries) {fee charge : Retirement.Tariff}
    (pay : Prices k xs fee charge)
include ok

include track in
theorem Ready.scanned (fresh : IDs) :
    scanned entries (action k (arrived xs i) (table k r) fresh V) =
      Retirement.work (payload k) (Discard.prune k (xs.take i).flatten (display r))
        (Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V))) old := by
  rw [Retirement.work,← ok.writes]
  simp only [Descriptor.scanned,action,List.map_map,Function.comp_def,makeJob]
  apply Path.sum_same
  intro H hH
  have mem := (List.mem_filter.mp hH).1
  simp only [Function.comp_apply,ok.read_slots mem,inputs,table,List.filter_map,List.map_map]
  apply Path.sum_same
  intro a ha
  obtain ⟨here,found⟩ := List.mem_filter.mp ha
  have prior : Old k xs i a := ok.stored _ here
  exact track _ here (prior.was_live (Bool.and_eq_true _ _ |>.mp found).2)

include pay in
theorem Ready.written (fresh : IDs) :
    written charge i (action k (arrived xs i) (table k r) fresh V) =
      ((Path.New (Discard.prune k (xs.take i).flatten (display r))
        (Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V)))).map (fee i)).sum := by
  rw [← ok.writes]
  simp only [Descriptor.written,action,List.map_map,Function.comp_def,makeJob]
  apply Path.sum_same
  intro H hH
  have mem := (List.mem_filter.mp hH).1
  exact pay i ok.inside H (sub_of_member ok.partition mem) (ok.contains H mem)

include pay track in
theorem Ready.tracks (uniform : Retirement.Uniform old) (fresh : IDs) :
    let now := evolve k (arrived xs i) r V
    let A := Discard.prune k (xs.take i).flatten (display r)
    let B := Discard.prune k (arrived xs i) (display now)
    Tracks k (arrived xs i) now (Retirement.update fee i A B old)
      (post charge i entries (action k (arrived xs i) (table k r) fresh V)) := by
  intro now A B a ha live
  obtain ⟨H,hH,rfl⟩ := List.mem_map.mp ha
  change alive k (arrived xs i) H = true at live
  rw [posted charge i entries hH live]
  change due charge i entries H (keeper k (arrived xs i) (table k r) H) = _
  cases pointer : keeper k (arrived xs i) (table k r) H with
  | none =>
    have create := (keeper_none live).mp pointer
    have nw : frozen k (arrived xs i) H ∈ Path.New A B := by
      rw [← ok.writes]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hH,create⟩)
    have unique : Path.Unique B := List.Pairwise.filter _ (clean_unique _)
    rw [ok.image hH create,Retirement.new_charge unique nw,due]
    exact pay _ ok.inside _ (sub_of_member ok.partition hH) (ok.contains _ hH)
  | some d =>
    obtain ⟨a,ha,rfl,same⟩ := ok.reused hH live pointer
    obtain ⟨member,_⟩ := ok.current hH live
    obtain ⟨_,x,hx,mem,fx⟩ := Discard.mem.mp member
    have prior : Old k xs i a := ok.stored _ ha
    have present : alive k (arrived xs i) a.shadow = true := by
      rw [prior.useful ok.ordered]
      exact decide_eq_true (show ∃ y ∈ arrived xs i, y ∈ a.surface ∧ Fresh k (arrived xs i) y from
        ⟨x,hx,same.2 x mem,fx⟩)
    have retained := prior.was_live present
    have fromOld : a.surface ∈ A := by
      unfold A
      rw [visible_eq ok.ordered ok.stored ok.previous]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ha,retained⟩)
    rw [Retirement.unchanged uniform fromOld same.symm,due]
    exact track a ha retained

end

#print axioms post_length
#print axioms price_perm
#print axioms Ready.scanned
#print axioms Ready.written
#print axioms Ready.tracks
end Ticket.LSM.Descriptor
