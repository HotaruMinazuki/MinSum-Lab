import PhysicalInput

/-! One version identifier suffices to route an entire old file to its
virtual destination before reading its rows. Frozen targets and the
virtual frame are controller data. Global latest-version information
is still needed when writing a newly materialized file. -/
namespace Ticket.LSM.Surface
open Machine Machine.Raw Machine.Whole

/-- The first version can be stored in the file descriptor. -/
def picked (part H : IDs) : Bool :=
  match part with
  | [] => false
  | x::_ => decide (x ∈ H)

theorem picked_witness {part H : IDs} (pick : picked part H = true) :
    ∃ x ∈ part, x ∈ H := by
  cases part with
  | nil => contradiction
  | cons x xs => exact ⟨x,List.mem_cons_self,of_decide_eq_true pick⟩

theorem picked_of {part H : IDs} (ne : part ≠ []) (sub : part ⊆ H) :
    picked part H = true := by
  cases part with
  | nil => contradiction
  | cons x xs => exact decide_eq_true (sub List.mem_cons_self)

theorem contains_all {part H : IDs} {V : Path.Frame} (nd : V.flatten.Nodup)
    (whole : Intact part V) (target : H ∈ V) {x : Nat} (mem : x ∈ part) (hit : x ∈ H) :
    part ⊆ H := by
  obtain ⟨G,hG,sub⟩ := whole (by intro empty; rw [empty] at mem; contradiction)
  have same := intersect nd hG target (sub mem) hit
  exact same ▸ sub

theorem picked_iff {part H : IDs} {V : Path.Frame} (nd : V.flatten.Nodup)
    (whole : Intact part V) (target : H ∈ V) :
    picked part H = true ↔ ∃ x ∈ part, x ∈ H := by
  refine ⟨picked_witness,?_⟩
  rintro ⟨x,hx,xh⟩
  exact picked_of (by intro empty; rw [empty] at hx; contradiction)
    (contains_all nd whole target hx xh)

theorem picked_all {part H : IDs} {V : Path.Frame} (nd : V.flatten.Nodup)
    (whole : Intact part V) (target : H ∈ V) (pick : picked part H = true) :
    part ⊆ H := by
  obtain ⟨x,hx,xh⟩ := picked_witness pick
  exact contains_all nd whole target hx xh

structure Aligned (k : Schema) (xs : List IDs) (vs cs : List Path.Frame) : Prop where
  cert : Certified xs vs
  route : Routed k xs cs
  visible : ∀ i, i < xs.length → Path.view cs i ⊆ Path.view (project k xs vs) i

theorem Aligned.projection {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (u : Raw.valid xs) (cert : Certified xs vs) :
    Aligned k xs vs (project k xs vs) :=
  ⟨cert,routed ord u cert,fun _ _ => List.Subset.refl _⟩

theorem Aligned.trim {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (u : Raw.valid xs) (cert : Certified xs vs) :
    Aligned k xs vs (Discard.collect k xs (project k xs vs)) :=
  ⟨cert,trimmed ord u cert,fun i _ => selected k xs _ 0 i⟩

theorem Aligned.latest {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Dyadic.Answers) :
    ∃ vs, Aligned k xs vs (Dyadic.Latest.output k xs obs) := by
  obtain ⟨vs,cert,eq⟩ := Whole.quick_lsm u k obs
  rw [Dyadic.Latest.output,eq]
  exact ⟨vs,Aligned.trim ord u cert⟩

theorem Aligned.link {k : Schema} {xs : List IDs} {vs cs : List Path.Frame}
    (ok : Aligned k xs vs cs) (ord : Ordered k xs) {i : Nat} (hi : i < xs.length)
    {g : IDs} (hg : g ∈ Path.view cs i) :
    g ≠ [] ∧ ∃ H ∈ Path.view vs i, Link k (Path.view cs i) g H := by
  have visible := ok.visible _ hi hg
  obtain ⟨H,hH,sub,only⟩ := anchor ord ok.cert hi visible
  refine ⟨?_,H,hH,sub,fun h hh => only h (ok.visible _ hi hh)⟩
  obtain ⟨_,_,_,disp⟩ := (snapshot (k:=k) ok.cert hi).slots
  rw [← disp] at visible
  exact clean_nonempty visible

structure Grouping (k : Schema) (u : IDs) (A : Path.Frame) (fresh : IDs)
    (B V : Path.Frame) : Prop where
  stage : Stage k u A fresh B
  unique : V.flatten.Nodup
  outputs : ∀ g ∈ B, g ≠ [] ∧ ∃ H ∈ V, Link k B g H
  old : ∀ f ∈ A, Intact (payload k f) V
  batch : Intact fresh V
  old_nd : (A.flatMap (payload k)).Nodup
  combined : (u ++ fresh).Nodup
  valid : Path.Unique B

theorem Aligned.grouping {k : Schema} {xs : List IDs} {vs cs : List Path.Frame}
    (ok : Aligned k xs vs cs) (ord : Ordered k xs) {i : Nat} (hi : i < xs.length) :
    Grouping k (xs.take i).flatten (Path.state cs i) (get xs i)
      (Path.view cs i) (Path.view vs i) := by
  have live : i < vs.length := by rw [← ok.cert.legal.1]; exact hi
  refine ⟨ok.route.step i hi,?_,fun _ hg => ok.link ord hi hg,?_,?_,?_,?_,?_⟩
  · rw [Path.view_get live]
    exact (ok.cert.start i live).partition
  · cases i with
    | zero => intro _ hf; contradiction
    | succ i =>
      intro f hf _
      obtain ⟨_,G,hG,sub,_⟩ := ok.link ord (i:=i) (by omega) hf
      rw [Path.view_get (show i < vs.length by omega)] at hG
      obtain ⟨H,target,_⟩ := ok.cert.old (Nat.le_succ i) live hG
      rw [Path.view_get live]
      exact ⟨H,target.1,fun _ hx => target.2.1 (sub hx)⟩
  · intro ne
    obtain ⟨H,target⟩ := ok.cert.batch (Nat.le_refl i) live ne
    rw [Path.view_get live]
    exact ⟨H,target.1,target.2.1⟩
  · cases i with
    | zero => exact .nil
    | succ i => exact ok.route.nodup (i:=i) (by omega)
  · rw [Fractional.arrived_step hi]
    exact arrived_nd ok.route.valid i
  · have now : i < cs.length := by rw [← ok.route.legal.1]; exact hi
    rw [Path.view_get now]
    exact (ok.route.legal.2 i now).1

def group (k : Schema) (A : Path.Frame) (H : IDs) : Path.Frame :=
  A.filter (fun f => picked (payload k f) H)

def rows (k : Schema) (A : Path.Frame) (fresh H : IDs) : IDs :=
  (group k A H).flatMap (payload k) ++ if picked fresh H then fresh else []

def produce (k : Schema) (u : IDs) (A : Path.Frame) (fresh H : IDs) : IDs :=
  (rows k A fresh H).filter (fun x => decide (Fresh k (u ++ fresh) x))

section
variable {k : Schema} {u fresh : IDs} {A B V : Path.Frame}
    (ok : Grouping k u A fresh B V)
include ok

theorem Grouping.produce_mem {g H : IDs} (hg : g ∈ Path.New A B)
    (hH : H ∈ V) (link : Link k B g H) (x : Nat) :
    x ∈ produce k u A fresh H ↔ x ∈ payload k g := by
  simp only [produce,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨source,live⟩
    have inBoth : x ∈ u ++ fresh ∧ x ∈ H := by
      rcases List.mem_append.mp source with old|current
      · obtain ⟨f,hf,xf⟩ := List.mem_flatMap.mp old
        obtain ⟨file,pick⟩ := List.mem_filter.mp hf
        exact ⟨List.mem_append_left _ (ok.stage.old.sub file (mem_payload.mp xf).1),
          picked_all ok.unique (ok.old _ file) hH pick xf⟩
      · split at current
        · rename_i pick
          exact ⟨List.mem_append_right _ current,picked_all ok.unique ok.batch hH pick current⟩
        · contradiction
    obtain ⟨h,hh,xh⟩ := ok.stage.now.present inBoth.1 live
    exact link.2 h hh x inBoth.2 xh ▸ xh
  · intro mem
    obtain ⟨source,live⟩ := (ok.stage.realize hg x).mp mem
    refine ⟨List.mem_append.mpr ?_,live⟩
    rcases source with ⟨_,current⟩|⟨f,hf,_,xf⟩
    · have pick := (picked_iff ok.unique ok.batch hH).mpr ⟨x,current,link.1 mem⟩
      exact Or.inr (by rw [if_pos pick]; exact current)
    · have pick := (picked_iff ok.unique (ok.old f hf) hH).mpr ⟨x,xf,link.1 mem⟩
      exact Or.inl (List.mem_flatMap.mpr ⟨f,List.mem_filter.mpr ⟨hf,pick⟩,xf⟩)

omit ok in
theorem filter_nd (p : IDs → Bool) {a : Path.Frame}
    (nd : (a.flatMap (payload k)).Nodup) :
    ((a.filter p).flatMap (payload k)).Nodup := by
  induction a with
  | nil => exact .nil
  | cons f a ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨file,rest,separate⟩ := List.pairwise_append.mp nd
    rw [List.filter_cons]
    split
    · rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨file,ih rest,?_⟩
      intro x hx y hy
      obtain ⟨g,hg,yg⟩ := List.mem_flatMap.mp hy
      exact separate x hx y (List.mem_flatMap.mpr ⟨g,(List.mem_filter.mp hg).1,yg⟩)
    · exact ih rest

theorem Grouping.rows_nodup (H : IDs) : (rows k A fresh H).Nodup := by
  obtain ⟨_,newnd,apart⟩ := List.pairwise_append.mp ok.combined
  refine List.pairwise_append.mpr ⟨filter_nd _ ok.old_nd,?_,?_⟩
  · split
    · exact newnd
    · exact .nil
  · intro x hx y hy
    obtain ⟨f,hf,xf⟩ := List.mem_flatMap.mp hx
    have old := ok.stage.old.sub (List.mem_filter.mp hf).1 (mem_payload.mp xf).1
    split at hy
    · exact apart x old y hy
    · contradiction

theorem Grouping.produce_perm {g H : IDs} (hg : g ∈ Path.New A B)
    (hH : H ∈ V) (link : Link k B g H) :
    (produce k u A fresh H).Perm (payload k g) := by
  have left : (produce k u A fresh H).Nodup := List.Pairwise.filter _ (ok.rows_nodup H)
  have right : (payload k g).Nodup := by
    obtain ⟨before,after,split⟩ := List.mem_iff_append.mp (Path.mem_new.mp hg).1
    have nd := ok.stage.nd
    rw [split,List.flatMap_append,List.flatMap_cons] at nd
    exact (List.pairwise_append.mp (List.pairwise_append.mp nd).2.1).1
  apply List.perm_iff_count.mpr
  intro x
  rw [count_once left,count_once right]
  simp only [ok.produce_mem hg hH link x]

omit ok in
/-- Every old file selected by its descriptor is leaving the old frame.
This includes files whose last surviving version was just overwritten. -/
theorem Grouping.retiring {g H f : IDs} (hg : g ∈ Path.New A B)
    (link : Link k B g H) (hf : f ∈ group k A H) : f ∈ Path.New B A := by
  obtain ⟨old,pick⟩ := List.mem_filter.mp hf
  obtain ⟨x,xf,xH⟩ := picked_witness pick
  refine Path.mem_new.mpr ⟨old,?_⟩
  rintro ⟨h,hh,same⟩
  have eq := link.2 h hh x xH (Retirement.physical_rows k _ _ same xf)
  subst h
  exact (Path.mem_new.mp hg).2 ⟨f,old,same.symm⟩

theorem Grouping.exclusive {g h G H part : IDs}
    (hg : g ∈ B) (hG : G ∈ V) (hH : H ∈ V)
    (lg : Link k B g G) (lh : Link k B h H)
    (useG : picked part G = true) (useH : picked part H = true) : g = h := by
  have eq : G = H := by
    cases part with
    | nil => contradiction
    | cons x xs =>
      exact intersect ok.unique hG hH (x:=x) (of_decide_eq_true useG) (of_decide_eq_true useH)
  subst G
  obtain ⟨x,xg⟩ := List.exists_mem_of_ne_nil _ (payload_nonempty (k:=k) (ok.outputs _ hg).1)
  exact lh.2 g hg x (lg.1 xg) xg

/-- Recover a destination from the *logical* target labels if the
controller has not already retained the shadow pointer. -/
def shadowOf (k : Schema) (V : Path.Frame) (g : IDs) : IDs :=
  (V.find? (picked (payload k g))).getD []

theorem Grouping.shadow {g : IDs} (hg : g ∈ B) :
    shadowOf k V g ∈ V ∧ Link k B g (shadowOf k V g) := by
  obtain ⟨ne,H,hH,link⟩ := ok.outputs _ hg
  have picks := picked_of (payload_nonempty ne) link.1
  unfold shadowOf
  cases hp : V.find? (picked (payload k g)) with
  | none => exact False.elim ((List.find?_eq_none.mp hp) H hH picks)
  | some G =>
    obtain ⟨x,xg,xG⟩ := picked_witness (List.find?_some hp)
    have eq := intersect ok.unique (List.mem_of_find?_eq_some hp) hH xG (link.1 xg)
    subst G
    exact ⟨hH,link⟩

theorem Grouping.realize {g : IDs} (hg : g ∈ Path.New A B) :
    (produce k u A fresh (shadowOf k V g)).Perm (payload k g) := by
  obtain ⟨hH,link⟩ := ok.shadow (Path.mem_new.mp hg).1
  exact ok.produce_perm hg hH link

end

#print axioms Aligned.grouping
#print axioms Aligned.latest
#print axioms Grouping.produce_perm
#print axioms Grouping.retiring
#print axioms Grouping.exclusive
#print axioms Grouping.realize
end Ticket.LSM.Surface
