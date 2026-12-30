import Discard
import HeapViewCausal

/-! Drop a complete frozen file as soon as it carries no current key.
The whole history stays covered. This transformation needs no prices. -/
namespace Ticket.LSM.Discard
open Machine Machine.Raw

def scan (k : Schema) (xs : List IDs) (i : Nat) : List Path.Frame → List Path.Frame
  | [] => []
  | c::cs => prune k (arrived xs i) c :: scan k xs (i+1) cs

def collect (k : Schema) (xs : List IDs) := scan k xs 0

inductive Saves : Path.Frame → Path.Frame → List Path.Frame → List Path.Frame → Prop where
  | nil {old prev} : Saves old prev [] []
  | cons {old prev c d cs ds} :
      Path.New old c = Path.New prev d → c.length ≤ d.length →
      Saves c d cs ds → Saves old prev (c::cs) (d::ds)

theorem Saves.lengths {a b : Path.Frame} {cs ds : List Path.Frame}
    (s : Saves a b cs ds) :
    cs.length = ds.length ∧ Path.reads cs ≤ Path.reads ds := by
  induction s with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons _ small _ ih =>
    exact ⟨congrArg Nat.succ ih.1,Nat.add_le_add small ih.2⟩

theorem path {k : Schema} {xs : List IDs} {p : Path.Input} {i : Nat}
    {cs : List Path.Frame} {r : List Slot} {v : IDs}
    (ord : Ordered k xs) (unique : valid xs) (born : p.born = birth xs)
    (stop : i+cs.length ≤ xs.length) (st : Stored k xs i r)
    (sub : ∀ g ∈ display r, g ⊆ v) (inc : v ⊆ arrived xs i)
    (good : Path.OriginalFrom p i cs) :
    let original := projectFrom k xs i r cs
    let a := scan k xs i original
    Path.OriginalFrom p i a ∧
      Saves (prune k v (display r)) (display r) a original := by
  induction cs generalizing i r v with
  | nil => exact ⟨trivial,.nil⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := good
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    have now := subset_frame born inside head
    have next := store st now
    have uncut := display_frame ord unique born inside head next (shadow_eq k _ _ _)
    have legal := keeps_cover ord born inside next uncut
    obtain ⟨rest,saves⟩ := ih (v:=arrived xs i) (by omega) next
      (fun _ h => (visible unique next h).2) (grow (Nat.le_succ i)) tail
    exact ⟨⟨legal,rest⟩,.cons (births sub now inc) (List.length_filter_le _ _) saves⟩

theorem safe {k : Schema} {xs : List IDs} {cs : List Path.Frame}
    (ord : Ordered k xs) (unique : valid xs) (cover : Raw.Covers xs cs) :
    let a := project k xs cs
    Raw.Covers xs (collect k xs a) ∧ Saves [] [] (collect k xs a) a := by
  let w := fun _ : Nat => 0
  have before := (fixed_original (weight:=w)).mpr cover
  have stop : 0+cs.length ≤ xs.length := by simp only [Nat.zero_add,cover.1,Nat.le_refl]
  have empty : Stored k xs 0 [] := by intro a h; contradiction
  obtain ⟨legal,saves⟩ := path (v:=[]) ord unique rfl stop empty
    (by intro g h; simp [display,clean] at h) (List.nil_subset _) before.2
  have base := (projection ord unique (p:=fun _ _ => 0)
    (by intro x i j hx ij hi; exact Nat.le_refl _) cover).1
  exact ⟨(fixed_original (weight:=w)).mp ⟨base.1.trans saves.lengths.1.symm,legal⟩,saves⟩

theorem online {k l : Schema} {xs ys : List IDs} {n : Nat}
    (same : xs.take n = ys.take n)
    (keys : ∀ i, i < n → Match k l (arrived xs i))
    {as bs : List Path.Frame} {i m : Nat} (limit : i+m ≤ n)
    (eq : as.take m = bs.take m) :
    (scan k xs i as).take m = (scan l ys i bs).take m := by
  induction m generalizing as bs i with
  | zero => rfl
  | succ m ih =>
    cases as with
    | nil =>
      cases bs with
      | nil => rfl
      | cons b bs => simp at eq
    | cons a as =>
      cases bs with
      | nil => simp at eq
      | cons b bs =>
        rw [List.take_succ_cons,List.take_succ_cons,List.cons.injEq] at eq
        obtain ⟨rfl,tail⟩ := eq
        have hi : i < n := by omega
        simp only [scan,List.take_succ_cons,prune,← arrived_eq same hi,
          useful_eq (keys i hi),ih (i:=i+1) (by omega) tail]

/-- Filtering commutes with reordering whole files in each frame. -/
theorem reorder {as bs : List Path.Frame} (r : Leftist.View.Reorder as bs)
    (k : Schema) (xs : List IDs) (i : Nat) :
    Leftist.View.Reorder (scan k xs i as) (scan k xs i bs) := by
  induction r generalizing i with
  | nil => exact .nil
  | cons now _ ih => exact .cons (now.filter _) (ih (i+1))

#print axioms safe
#print axioms Saves.lengths
#print axioms online
#print axioms reorder
end Ticket.LSM.Discard
