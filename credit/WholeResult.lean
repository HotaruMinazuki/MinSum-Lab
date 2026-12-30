import WholeTimeline
import HeapViewCausal

/-! Packaged endpoints on actual output paths. No price monotonicity
is required to obtain intactness, coverage or disjointness for the
rational and finite-quotation controllers. LSM claims explicitly concern
the virtual partition before frozen physical projection. -/
namespace Ticket.Machine.Whole
open Raw.Fractional Dyadic

theorem frame_ok {A : Path.Frame} (nd : A.flatten.Nodup) (nonempty : ∀ f ∈ A, f ≠ []) :
    Path.Unique A ∧ ∀ f ∈ A, f.Nodup := by
  induction A with
  | nil => exact ⟨.nil,by simp⟩
  | cons f fs ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨first,other,sep⟩ := List.pairwise_append.mp nd
    obtain ⟨live,real⟩ := List.forall_mem_cons.mp nonempty
    obtain ⟨unique,sets⟩ := ih other real
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ live
    refine ⟨List.pairwise_cons.mpr ⟨?_,unique⟩,List.forall_mem_cons.mpr ⟨first,sets⟩⟩
    intro g hg same
    exact sep x hx x (List.mem_flatten.mpr ⟨g,hg,same.1 x hx⟩) rfl

theorem Runs.covers {xs : List IDs} {fs : List Path.Frame} (z : Runs [] xs fs)
    (u : Raw.valid xs) : Raw.Covers xs fs := by
  refine ⟨z.length.symm,?_⟩
  intro i hi
  obtain ⟨nd,real,perm⟩ := z.partition u hi
  obtain ⟨unique,sets⟩ := frame_ok nd real
  exact ⟨unique,sets,fun x => perm.mem_iff.symm.trans List.mem_flatten⟩

structure Transfer (A : Path.Frame) (xs : List IDs) (B : Path.Frame) : Prop where
  labels : B.flatten.Perm (A.flatten ++ xs.flatten)
  partition : B.flatten.Nodup
  nonempty : ∀ g ∈ B, g ≠ []
  old : ∀ f ∈ A, ∃ g, Destination f B g ∧ (Path.Same f g ∨ g ∈ Path.New A B)
  fresh : ∀ f ∈ xs, f ≠ [] → ∃ g, Destination f B g ∧ g ∈ Path.New A B
  assembled : ∀ g ∈ B, Path.Same g (inputs (A ++ xs) g).flatten

theorem Reaches.transfer {A B : Path.Frame} {xs : List IDs} (z : Reaches A xs B)
    (old : ∀ f ∈ A, f ≠ []) (nd : B.flatten.Nodup) : Transfer A xs B :=
  ⟨z.labels,nd,z.files,fun f h => z.old nd h (old f h),fun _ h ne => z.fresh nd h ne,
    fun _ h => z.assembled nd h⟩

structure Certified (xs : List IDs) (fs : List Path.Frame) : Prop where
  legal : Raw.Covers xs fs
  steps : Runs [] xs fs
  start : ∀ j, ∀ hj : j < fs.length, Transfer [] (xs.take (j+1)) fs[j]
  across : ∀ i j, ∀ le : i ≤ j, ∀ hj : j < fs.length,
    Transfer (fs[i]'(by omega)) (between xs i j) fs[j]

theorem certify {xs : List IDs} {fs : List Path.Frame} (u : Raw.valid xs) (z : Runs [] xs fs) :
    Certified xs fs := by
  refine ⟨z.covers u,z,?_,?_⟩
  · intro j hj
    exact (z.until hj).transfer (by simp) (z.partition u hj).1
  · intro i j le hj
    exact (z.across le hj).transfer (z.partition u (i:=i) (by omega)).2.1 (z.partition u hj).1

theorem Certified.old {xs : List IDs} {fs : List Path.Frame} (z : Certified xs fs)
    {i j : Nat} (le : i ≤ j) (hj : j < fs.length) {f : IDs}
    (hf : f ∈ fs[i]'(by omega)) :
    ∃ g, Destination f fs[j] g ∧ (Path.Same f g ∨ g ∈ Path.New (fs[i]'(by omega)) fs[j]) :=
  (z.across i j le hj).old f hf

theorem Certified.batch {xs : List IDs} {fs : List Path.Frame} (z : Certified xs fs)
    {i j : Nat} (le : i ≤ j) (hj : j < fs.length) (ne : Raw.get xs i ≠ []) :
    ∃ g, Destination (Raw.get xs i) fs[j] g := by
  have hi : i < xs.length := by rw [z.legal.1]; omega
  have here : Raw.get xs i ∈ xs.take (j+1) := by
    rw [Raw.get,List.getElem?_eq_getElem hi]
    have mem : i < (xs.take (j+1)).length := by rw [List.length_take]; omega
    have h := List.getElem_mem (l:=xs.take (j+1)) mem
    rw [List.getElem_take] at h
    exact h
  obtain ⟨g,place,_⟩ := (z.start j hj).fresh _ here ne
  exact ⟨g,place⟩

theorem Certified.raw_union {xs : List IDs} {fs : List Path.Frame} (z : Certified xs fs)
    {j : Nat} (hj : j < fs.length) {g : IDs} (hg : g ∈ fs[j]) :
    Path.Same g (inputs (xs.take (j+1)) g).flatten := (z.start j hj).assembled _ hg

theorem rational_path {xs : List IDs} (u : Raw.valid xs) (p : Tape) :
    Certified xs (accelerated xs p) := certify u (rational xs p)

theorem heap_path {xs : List IDs} (u : Raw.valid xs) (p : Tape) :
    Certified xs (Leftist.online xs p) := certify u (heap u p)

theorem view_path {xs : List IDs} (u : Raw.valid xs) (p : Tape) :
    Certified xs (Leftist.View.online xs p) := certify u (view u p)

theorem grid_path {xs : List IDs} {p : Nat → Nat → Nat} {q : Nat} (u : Raw.valid xs)
    (fall : Raw.Falling xs p) (pos : 0 < q) :
    Certified xs (Raw.schedule (Raw.dynamic xs p fall) xs q pos) := by
  let fees : Tape := fun i x => ⟨p i x,q,pos⟩
  have good : Decreasing xs fees := fun hx le inside => Nat.mul_le_mul_right _ (fall hx le inside)
  have units : Compatible xs fees q := fun _ _ _ _ => Nat.dvd_refl _
  have price : numerator fees q = p := by
    funext i x
    simp only [fees,numerator,Fee.units,Nat.div_self pos,Nat.mul_one]
  have result := rational_path u fees
  rw [accelerated_eq,onlineFees_eq u good,stream_eq pos u good units,compute,price] at result
  exact result

theorem heaped_path {xs : List IDs} (u : Raw.valid xs) (obs : Answers) :
    Certified xs (Heaped.raw xs obs) := by
  rw [Heaped.raw_eq u]
  exact rational_path u _

theorem quick_path {xs : List IDs} (u : Raw.valid xs) (obs : Answers) :
    Certified xs (Quick.raw xs obs) :=
  certify u ((rational xs (tape xs obs)).perm .nil (Quick.raw_perm u obs))

theorem lsm_path {xs : List IDs} (u : Raw.valid xs) (k : LSM.Schema) (p : Tape) :
    ∃ fs, Certified xs fs ∧ LSM.Stream.schedule k xs p = LSM.project k xs fs :=
  ⟨_,rational_path u (LSM.Stream.virtualPrice k xs p),rfl⟩

theorem heaped_lsm {xs : List IDs} (u : Raw.valid xs) (k : LSM.Schema) (obs : Answers) :
    ∃ fs, Certified xs fs ∧ Heaped.projected k xs obs = LSM.project k xs fs := by
  rw [Heaped.projected_eq u]
  exact lsm_path u k _

theorem quick_lsm {xs : List IDs} (u : Raw.valid xs) (k : LSM.Schema) (obs : Answers) :
    ∃ fs, Certified xs fs ∧ Quick.projected k xs obs = LSM.project k xs fs := by
  obtain ⟨fs,order,output⟩ :=
    Quick.simulate (Quick.initial xs obs) (rem:=xs) u List.drop_zero (some k)
  exact ⟨fs,certify u ((rational xs (Cached.source (some k) xs obs)).perm .nil order),output⟩

#print axioms certify
#print axioms Certified.old
#print axioms Certified.batch
#print axioms Certified.raw_union
#print axioms rational_path
#print axioms heap_path
#print axioms view_path
#print axioms grid_path
#print axioms heaped_path
#print axioms quick_path
#print axioms lsm_path
#print axioms heaped_lsm
#print axioms quick_lsm
end Ticket.Machine.Whole

