import LSM

/-!
Prefix-by-prefix infinite pigeonhole argument. A complete frame is chosen
only among outcomes at unboundedly many resolutions consistent with all
earlier choices. Each decision depends only on the already seen prefix.
This module is noncomputable and is separate from the executable machine.
-/
namespace Ticket.Compact
open Machine Machine.Raw

def Frequent (p : Nat → Prop) := ∀ b, ∃ j ≥ b, p j

theorem distribute {α : Type} (p : Nat → Prop) (v : Nat → α) (choices : List α)
    (many : Frequent (fun j => p j ∧ v j ∈ choices)) :
    ∃ a, Frequent (fun j => p j ∧ v j = a) := by
  induction choices with
  | nil =>
    obtain ⟨j,_,_,bad⟩ := many 0
    contradiction
  | cons a rest ih =>
    by_cases often : Frequent (fun j => p j ∧ v j = a)
    · exact ⟨a,often⟩
    · apply ih
      unfold Frequent at often
      obtain ⟨bound,never⟩ := Classical.not_forall.mp often
      intro b
      obtain ⟨j,hj,good,mem⟩ := many (max b bound)
      refine ⟨j,by omega,good,?_⟩
      rcases List.mem_cons.mp mem with eq|h
      · exact False.elim (never ⟨j,by omega,good,eq⟩)
      · exact h

abbrev Tape := Nat → List Path.Frame

noncomputable def choose (p : Nat → Prop) (v : Nat → Path.Frame) : Path.Frame := by
  classical
  exact if h : ∃ a, Frequent (fun j => p j ∧ v j = a) then Classical.choose h else []

theorem chosen (p : Nat → Prop) (v : Nat → Path.Frame) (choices : List Path.Frame)
    (many : Frequent (fun j => p j ∧ v j ∈ choices)) :
    Frequent (fun j => p j ∧ v j = choose p v) := by
  have ok := distribute p v choices many
  rw [choose,dif_pos ok]
  exact Classical.choose_spec ok

noncomputable def output (t : Tape) : Nat → List Path.Frame
  | 0 => []
  | n+1 =>
    let prev := output t n
    prev ++ [choose (fun j => (t j).take n = prev) (fun j => Path.view (t j) n)]

theorem length (t : Tape) (n : Nat) : (output t n).length = n := by
  induction n <;> simp [output, *]

theorem prefix_eq {n m : Nat} (t : Tape) (le : n ≤ m) :
    (output t m).take n = output t n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases last : n = m+1
    · subst n
      exact List.take_of_length_le (Nat.le_of_eq (length t _))
    · have short : n ≤ m := by omega
      rw [output,List.take_append_of_le_length (by rw [length]; exact short)]
      exact ih short

theorem causal {t s : Tape} {n : Nat}
    (same : ∀ j, (t j).take n = (s j).take n) : output t n = output s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old : ∀ j, (t j).take n = (s j).take n := by
      intro j
      have h := congrArg (List.take n) (same j)
      simpa only [List.take_take,Nat.min_eq_left (Nat.le_succ n)] using h
    have frame : (fun j => Path.view (t j) n) = (fun j => Path.view (s j) n) := by
      funext j
      have h := congrArg (fun cs => Path.view cs n) (same j)
      simpa [Path.view,List.getElem?_take] using h
    simp only [output,ih old,old,frame]

/-- An explicit finite list suffices, including all orderings. -/
def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap fun a => (words alphabet n).map (List.cons a)

theorem word_mem {α : Type} {a xs : List α} {n : Nat} (sub : xs ⊆ a) (size : xs.length ≤ n) :
    xs ∈ words a n := by
  induction n generalizing xs with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    subst xs
    exact List.mem_cons_self
  | succ n ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      have small : xs ⊆ a := fun _ hx => sub (List.mem_cons_of_mem _ hx)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,sub List.mem_cons_self,
        List.mem_map.mpr ⟨xs,ih small (Nat.le_of_succ_le_succ size),rfl⟩⟩)

theorem one_total {α : Type} (a : List α) : total (fun _ => 1) a = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => rw [total_cons,ih,List.length_cons,Nat.add_comm]

theorem allowed {α : Type} [DecidableEq α] {a xs : List α} (sub : xs ⊆ a) (nd : xs.Nodup) :
    xs ∈ words a a.length := by
  apply word_mem sub
  rw [← one_total xs,← one_total a]
  exact LSM.support nd (fun _ h _ => ⟨sub h,Nat.le_refl _⟩)

def frames (u : IDs) :=
  let files := words u u.length
  words files files.length

theorem finite_view {xs : List IDs} {cs : List Path.Frame} {n : Nat}
    (good : Raw.Covers xs cs) (lt : n < xs.length) :
    Path.view cs n ∈ frames (arrived xs n) := by
  have inside : n < cs.length := by rw [← good.1]; exact lt
  obtain ⟨uq,nd,cov⟩ := good.2 n inside
  rw [Path.view_get inside]
  have nn : cs[n].Nodup := List.Pairwise.imp
    (S := fun a b => a ≠ b) (fun {a b} h eq => h (by subst b; exact Path.Same.refl a)) uq
  apply allowed _ nn
  intro f hf
  exact allowed (fun x hx => (cov x).mpr ⟨f,hf,hx⟩) (nd f hf)

theorem recurrent {xs : List IDs} {t : Tape} (good : ∀ j, Raw.Covers xs (t j))
    {n : Nat} (le : n ≤ xs.length) :
    Frequent (fun j => (t j).take n = output t n) := by
  induction n with
  | zero => exact fun b => ⟨b,Nat.le_refl _,rfl⟩
  | succ n ih =>
    let p := fun j => (t j).take n = output t n
    let v := fun j => Path.view (t j) n
    have many : Frequent (fun j => p j ∧ v j ∈ frames (arrived xs n)) := by
      intro b
      obtain ⟨j,hj,eq⟩ := ih (by omega) b
      exact ⟨j,hj,eq,finite_view (good j) le⟩
    intro b
    obtain ⟨j,hj,left,right⟩ := chosen p v _ many b
    have inside : n < (t j).length := by rw [← (good j).1]; exact le
    refine ⟨j,hj,?_⟩
    change (t j).take (n+1) = output t (n+1)
    rw [List.take_succ_eq_append_getElem inside,← Path.view_get inside]
    unfold p at left
    change (t j).take n ++ [v j] = _
    rw [left,right]
    rfl

theorem extract {xs : List IDs} {t : Tape} (good : ∀ j, Raw.Covers xs (t j)) :
    Raw.Covers xs (output t xs.length) ∧ Frequent (fun j => t j = output t xs.length) := by
  have many : Frequent (fun j => t j = output t xs.length) := by
    intro b
    obtain ⟨j,hj,eq⟩ := recurrent good (Nat.le_refl xs.length) b
    rw [List.take_of_length_le (Nat.le_of_eq (good j).1.symm)] at eq
    exact ⟨j,hj,eq⟩
  obtain ⟨j,_,eq⟩ := many 0
  exact ⟨eq ▸ good j,many⟩

#print axioms Ticket.Compact.causal
#print axioms Ticket.Compact.extract
end Ticket.Compact
