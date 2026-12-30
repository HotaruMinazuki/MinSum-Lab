import WholeResult

/-! A frozen physical file is billed on the locally newest rows only.
Its logical set may overlap another file, while its payload of materialized
versions is contained in its own disjoint virtual shadow. -/
namespace Ticket.LSM.Surface
open Machine Machine.Raw Machine.Whole

def payload (k : Schema) (f : IDs) := f.filter (fun x => decide (Fresh k f x))

theorem mem_payload {k : Schema} {f : IDs} {x : Nat} :
    x ∈ payload k f ↔ x ∈ f ∧ Fresh k f x := by simp [payload]

theorem payload_nonempty {k : Schema} {f : IDs} (ne : f ≠ []) : payload k f ≠ [] := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨y,hy,live,_⟩ := newest k hx
  have present : y ∈ payload k f := mem_payload.mpr ⟨hy,live⟩
  intro empty
  rw [empty] at present
  contradiction

theorem payload_weight (k : Schema) (p : Nat → Nat) (f : IDs) :
    localPrice k p f = total p (payload k f) := by
  suffices ∀ g : IDs, total (charge k p f) g =
      total p (g.filter (fun x => decide (Fresh k f x))) from this f
  intro g
  induction g with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons,ih,List.filter_cons]
    by_cases live : Fresh k f x <;> simp [charge,live]

structure Snapshot (k : Schema) (xs : List IDs) (i : Nat)
    (v past now : Path.Frame) : Prop where
  slots : ∃ r, Stored k xs (i+1) r ∧ virtual r = v ∧ display r = now
  birth : ∀ g ∈ Path.New past now, ∃ f ∈ v, frozen k (arrived xs i) f = g

theorem from_snapshot {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    {vs : List Path.Frame} (old : Stored k xs i r)
    (sub : ∀ j, j < vs.length → ∀ f ∈ Path.view vs j, f ⊆ arrived xs (i+j))
    {n : Nat} (inside : n < vs.length) :
    let ps := projectFrom k xs i r vs
    Snapshot k xs (i+n) (Path.view vs n) (Path.view (display r :: ps) n) (Path.view ps n) := by
  induction vs generalizing i r n with
  | nil => contradiction
  | cons v vs ih =>
    let a := evolve k (arrived xs i) r v
    have head : ∀ f ∈ v, f ⊆ arrived xs i := sub 0 (Nat.zero_lt_succ _)
    have next : Stored k xs (i+1) a := store old head
    cases n with
    | zero =>
      refine ⟨⟨a,next,shadow_eq _ _ _ _,rfl⟩,?_⟩
      intro g hg
      have birth : g ∈ Path.New (display r) (display (evolve k (arrived xs i) r v)) := hg
      obtain ⟨f,hf,eq⟩ := List.mem_map.mp (display_new birth)
      exact ⟨f,(Path.mem_new.mp hf).1,eq⟩
    | succ n =>
      have tail : ∀ j, j < vs.length → ∀ f ∈ Path.view vs j, f ⊆ arrived xs (i+1+j) := by
        intro j hj
        have rest := sub (j+1) (Nat.succ_lt_succ hj)
        rw [Path.view_succ,show i+(j+1) = i+1+j by omega] at rest
        exact rest
      simp only [projectFrom,Path.view_succ,show i+(n+1) = i+1+n by omega]
      exact ih next tail (Nat.lt_of_succ_lt_succ inside)

theorem snapshot {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (cert : Certified xs vs) {i : Nat} (hi : i < xs.length) :
    Snapshot k xs i (Path.view vs i) (Path.state (project k xs vs) i)
      (Path.view (project k xs vs) i) := by
  have sub : ∀ j, j < vs.length → ∀ f ∈ Path.view vs j, f ⊆ arrived xs (0+j) := by
    intro j hj f hf x hx
    rw [Nat.zero_add]
    rw [Path.view_get hj] at hf
    exact (cert.legal.2 j hj).2.2 x |>.mpr ⟨f,hf,hx⟩
  have initial : Stored k xs 0 [] := by intro a h; contradiction
  have point := from_snapshot initial sub (i:=0) (n:=i) (by rw [← cert.legal.1]; exact hi)
  rw [Nat.zero_add] at point
  have prev : Path.view (display [] :: project k xs vs) i = Path.state (project k xs vs) i := by
    cases i with
    | zero => rfl
    | succ i => exact Path.view_succ _ _ _
  rw [← prev]
  exact point

theorem in_shadow {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (store : Stored k xs i r) {a : Slot} (ha : a ∈ r) :
    payload k a.surface ⊆ a.shadow := by
  obtain ⟨s,_,f,sub,same,image⟩ := store a ha
  rw [image]
  intro x hx
  obtain ⟨mem,live⟩ := mem_payload.mp hx
  exact same.2 x (fresh_image ord (arrived_sub xs s) sub mem live).1

def Link (k : Schema) (B : Path.Frame) (g f : IDs) :=
  payload k g ⊆ f ∧ ∀ h ∈ B, ∀ x ∈ f, x ∈ payload k h → h = g

theorem anchor {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (cert : Certified xs vs) {i : Nat} (hi : i < xs.length)
    {g : IDs} (hg : g ∈ Path.view (project k xs vs) i) :
    ∃ f ∈ Path.view vs i, Link k (Path.view (project k xs vs) i) g f := by
  have inside : i < vs.length := by rw [← cert.legal.1]; exact hi
  have nd : (Path.view vs i).flatten.Nodup := by
    rw [Path.view_get inside]
    exact (cert.start i inside).partition
  have unique : Path.Unique (Path.view vs i) := by
    rw [Path.view_get inside]
    exact (cert.legal.2 i inside).1
  obtain ⟨r,stored,virt,showing⟩ := (snapshot (k:=k) cert hi).slots
  rw [← showing] at hg ⊢
  rw [← virt] at nd unique ⊢
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
  have shadow : a.shadow ∈ virtual r := List.mem_map_of_mem ha
  refine ⟨_,shadow,in_shadow ord stored ha,?_⟩
  intro h hh x hx present
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (clean_sub _ hh)
  have eq := intersect nd shadow (List.mem_map_of_mem hb) hx (in_shadow ord stored hb present)
  have same : Path.Same b.shadow a.shadow := by rw [eq]; exact Path.Same.refl _
  exact congrArg Slot.surface (Leftist.View.one_slot unique hb ha same)

theorem payload_unique {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (cert : Certified xs vs) {i : Nat} (hi : i < xs.length)
    {g h : IDs} {x : Nat} (hg : g ∈ Path.view (project k xs vs) i)
    (hh : h ∈ Path.view (project k xs vs) i) (xg : x ∈ payload k g) (xh : x ∈ payload k h) :
    g = h := by
  obtain ⟨f,_,sub,unique⟩ := anchor ord cert hi hh
  exact unique g hg x (sub xh) xg

theorem payload_frame {k : Schema} {B : Path.Frame} (unique : Path.Unique B)
    (sets : ∀ f ∈ B, f.Nodup)
    (single : ∀ g ∈ B, ∀ h ∈ B, ∀ x ∈ payload k g, x ∈ payload k h → g = h) :
    (B.flatMap (payload k)).Nodup := by
  induction B with
  | nil => exact .nil
  | cons g B ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp unique
    obtain ⟨valid,old⟩ := List.forall_mem_cons.mp sets
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.filter _ valid,
      ih tail old (fun f hf h hh => single f (List.mem_cons_of_mem _ hf) h
        (List.mem_cons_of_mem _ hh)),?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨h,hh,xh⟩ := List.mem_flatMap.mp hy
    have same := single g List.mem_cons_self h (List.mem_cons_of_mem _ hh) x hx xh
    exact head h hh (by rw [same]; exact Path.Same.refl _)

theorem payload_nodup {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (u : Raw.valid xs) (cert : Certified xs vs)
    {i : Nat} (hi : i < xs.length) :
    ((Path.view (project k xs vs) i).flatMap (payload k)).Nodup := by
  obtain ⟨r,st,_,disp⟩ := (snapshot (k:=k) cert hi).slots
  apply payload_frame
  · rw [← disp]
    exact clean_unique _
  · rw [← disp]
    exact fun _ h => (visible u st h).1
  · exact fun _ hg _ hh _ xg xh => payload_unique ord cert hi hg hh xg xh

#print axioms payload_weight
#print axioms snapshot
#print axioms anchor
#print axioms payload_unique
#print axioms payload_nodup
end Ticket.LSM.Surface

