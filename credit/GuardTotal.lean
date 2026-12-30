import GuardProject
import Resident

/-! The comparator need keep only current versions (including tombstones).
Its files may overlap or change on empty steps. -/

namespace Ticket.LSM.Guarded
open Machine Machine.Raw Resident

theorem one_file {k : Schema} {xs : List IDs} {i : Nat} {f : IDs}
    (ord : Ordered k xs) (u : Raw.valid xs) (p : Nat → Nat → Nat)
    (sub : f ⊆ arrived xs i) :
    total (down k xs p i) (older k xs f) ≤ localPrice k (p i) f := by
  apply Nat.le_trans _ (down_le k sub)
  apply LSM.support (List.Pairwise.filter _ u)
  intro x hx pos
  have live : Fresh k (arrived xs i) x := by
    apply Classical.byContradiction
    intro h
    simp [down,charge,h] at pos
  obtain ⟨inside,y,hy,key,le⟩ := mem_older.mp hx
  have eq := ord.unique x inside y (arrived_sub xs i (sub hy)) key
    (Nat.le_antisymm le (live y (sub hy) key.symm))
  exact ⟨eq.symm ▸ hy,Nat.le_refl _⟩

theorem offline_from {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (u : Raw.valid xs) (fall : Falling xs p)
    {i : Nat} (prev : Path.Frame) {cs : List Path.Frame}
    (path : ∀ j, ∀ h : j < cs.length, At k xs (i+j) cs[j]) :
    Path.buildFrom (dynamic xs (down k xs p) (dropping k fall)) i
      (lift k xs prev) (cs.map (lift k xs)) ≤ LSM.buildFrom k p i prev cs := by
  induction cs generalizing i prev with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have current : At k xs i c := path 0 (by simp)
    have tail : ∀ j, ∀ h : j < cs.length, At k xs (i+1+j) cs[j] := by
      intro j h
      rw [show i+1+j = i+(j+1) by omega]
      exact path (j+1) (Nat.succ_lt_succ h)
    rw [List.map_cons,Path.buildFrom,LSM.buildFrom]
    apply Nat.add_le_add _ (ih c tail)
    calc
      _ ≤ total (total (down k xs p i)) ((Path.New prev c).map (older k xs)) := by
        apply LSM.support (new_nodup k xs prev c)
        exact fun _ h _ => ⟨new_sub k xs prev c h,Nat.le_refl _⟩
      _ = total (fun f => total (down k xs p i) (older k xs f)) (Path.New prev c) := by
        simp only [total,List.map_map,Function.comp_def]
      _ ≤ _ := by
        apply total_mono
        intro f hf
        exact one_file ord u p (current.1 f (Path.mem_new.mp hf).1).2

theorem offline {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (u : Raw.valid xs) (fall : Falling xs p)
    {cs : List Path.Frame} (path : Resident.Holds k xs cs) (q : Nat) :
    let a := dynamic xs (down k xs p) (dropping k fall)
    let cmp := cs.map (lift k xs)
    Path.Original a cmp ∧ Path.build a cmp + Path.reads cmp*q ≤ LSM.score k p q cs := by
  have cost := offline_from (i:=0) (cs:=cs) ord u fall []
    (fun j h => by rw [Nat.zero_add]; exact path.2 j h)
  exact ⟨dynamic_original.mpr (covers ord u path),
    Nat.add_le_add cost (Nat.mul_le_mul_right q (shorter k xs cs))⟩

def plan (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat)
    (fall : Falling xs p) (q : Nat) (pos : 0 < q) :=
  Guard.online (dynamic xs (down k xs p) (dropping k fall)) (Raw.get xs) q pos

def algorithm (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat)
    (fall : Falling xs p) (q : Nat) (pos : 0 < q) :=
  output k xs (plan k xs p fall q pos)

theorem certified {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (u : Raw.valid xs) (fall : Falling xs p)
    (paid : Positive k xs p) {q : Nat} (pos : 0 < q) :
    let fs := algorithm k xs p fall q pos
    Raw.Covers xs fs ∧ ∀ cmp, Resident.Holds k xs cmp →
      LSM.score k p q fs ≤ 5*LSM.score k p q cmp ∧
      Path.reads fs*q ≤ LSM.score k p q cmp ∧
      ((∃ x, birth xs x < xs.length) → LSM.score k p q fs + q ≤ 5*LSM.score k p q cmp) := by
  let a := dynamic xs (down k xs p) (dropping k fall)
  have feed : Batches a (Raw.get xs) := dynamic_batches u
  obtain ⟨legal,write,read⟩ := projected ord u fall paid (Guard.accepted pos feed)
  have reads := Nat.mul_le_mul_right q read
  have charge := Nat.add_le_add write reads
  refine ⟨legal,?_⟩
  intro cmp hc
  obtain ⟨good,low⟩ := offline ord u fall hc q
  obtain ⟨bill,probes⟩ := Guard.basic pos feed good
  have bound := Nat.mul_le_mul_left 5 low
  refine ⟨Nat.le_trans charge (Nat.le_trans bill bound),
    Nat.le_trans reads (Nat.le_trans probes low),?_⟩
  intro present
  exact Nat.le_trans (Nat.add_le_add_right charge q)
    (Nat.le_trans (Guard.saved pos feed present good) bound)

#print axioms offline
#print axioms certified
end Ticket.LSM.Guarded
