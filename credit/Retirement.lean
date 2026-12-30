import WholeRouted

/-! Read each retiring file once at its original on-disk size. A file's
representative can change its list order while the set remains the same.
The birth tariff is arbitrary and may depend on that original order. -/
namespace Ticket.Machine.Retirement

abbrev Tariff := Nat → IDs → Nat
abbrev Balance := IDs → Nat

def writesFrom (fee : Nat → IDs → Nat) (i : Nat) (prev : Path.Frame) :
    List Path.Frame → Nat
  | [] => 0
  | c::cs => ((Path.New prev c).map (fee i)).sum + writesFrom fee (i+1) c cs

def initial : Balance := fun _ => 0

def posted (price : Balance) (C : Path.Frame) (f : IDs) :=
  (C.map (fun g => if Path.Same f g then price g else 0)).sum

def update (fee : Tariff) (i : Nat) (prev now : Path.Frame) (old : Balance) : Balance :=
  fun f => if Path.Seen f prev then old f else posted (fee i) now f

def inputFrom (fee : Tariff) (i : Nat) (prev : Path.Frame) (old : Balance) :
    List Path.Frame → Nat
  | [] => 0
  | c::cs => ((Path.New c prev).map old).sum +
      inputFrom fee (i+1) c (update fee i prev c old) cs

def residual (fee : Tariff) (i : Nat) (prev : Path.Frame) (old : Balance) :
    List Path.Frame → Nat
  | [] => (prev.map old).sum
  | c::cs => residual fee (i+1) c (update fee i prev c old) cs

def input (fee : Nat → IDs → Nat) (cs : List Path.Frame) : Nat := inputFrom fee 0 [] initial cs

def Uniform (old : Balance) := ∀ f g, Path.Same f g → old f = old g

theorem unique_member {A : Path.Frame} (one : Path.Unique A)
    {f g : IDs} (hf : f ∈ A) (hg : g ∈ A) (eq : Path.Same f g) : f = g := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp one
    rcases List.mem_cons.mp hf with rfl|first
    · rcases List.mem_cons.mp hg with rfl|second
      · rfl
      · exact False.elim (head g second eq)
    · rcases List.mem_cons.mp hg with rfl|second
      · exact False.elim (head f first eq.symm)
      · exact ih tail first second

theorem posted_at {C : Path.Frame} (unique : Path.Unique C) {f : IDs} (hf : f ∈ C)
    (price : Balance) : posted price C f = price f := by
  have here : Path.Seen f C := ⟨f,hf,Path.Same.refl _⟩
  calc
    _ = (C.map (fun g => if Path.Same f g then price f else 0)).sum := by
      apply Path.sum_same
      intro g hg
      by_cases same : Path.Same f g
      · rw [unique_member unique hf hg same]
      · simp [same]
    _ = price f := by rw [Path.row_total _ _ _ unique,if_pos here]

theorem posted_uniform (price : Balance) (C : Path.Frame) : Uniform (posted price C) := by
  intro f g eq
  apply Path.sum_same
  intro h _
  have iff : Path.Same f h ↔ Path.Same g h := ⟨eq.symm.trans,eq.trans⟩
  simp only [iff]

theorem update_uniform {old : Balance} (consistent : Uniform old) (fee : Tariff)
    (i : Nat) (A B : Path.Frame) : Uniform (update fee i A B old) := by
  intro f g eq
  simp only [update,Path.Seen.congr eq A,consistent f g eq,posted_uniform (fee i) B f g eq]

theorem unchanged {A B : Path.Frame} {old : Balance} {g f : IDs} (consistent : Uniform old)
    (hf : f ∈ A) (same : Path.Same g f) (fee : Tariff) (i : Nat) :
    update fee i A B old g = old f := by
  have seen : Path.Seen g A := ⟨f,hf,same⟩
  rw [update,if_pos seen,consistent g f same]

theorem new_charge {A B : Path.Frame} (one : Path.Unique B) {g : IDs}
    (hg : g ∈ Path.New A B) (fee : Tariff) (i : Nat) (old : Balance) :
    update fee i A B old g = fee i g := by
  obtain ⟨here,fresh⟩ := Path.mem_new.mp hg
  rw [update,if_neg fresh,posted_at one here]

theorem balance {A B : Path.Frame} {old : Balance} (before : Path.Unique A)
    (after : Path.Unique B) (consistent : Uniform old) (fee : Tariff) (i : Nat) :
    ((Path.New B A).map old).sum + (B.map (update fee i A B old)).sum =
      ((Path.New A B).map (fee i)).sum + (A.map old).sum := by
  have left := Path.split_frame B A old
  have right := Path.split_frame A B (update fee i A B old)
  have keep := Path.common A B old consistent before after
  have newBill : ((Path.New A B).map (update fee i A B old)).sum =
      ((Path.New A B).map (fee i)).sum :=
    Path.sum_same _ _ _ (fun _ hg => new_charge after hg fee i old)
  have oldBill : (B.map (fun f => if Path.Seen f A then update fee i A B old f else 0)).sum =
      (B.map (fun f => if Path.Seen f A then old f else 0)).sum := by
    apply Path.sum_same
    intro f _
    by_cases here : Path.Seen f A <;> simp [update,here]
  rw [newBill,oldBill,← keep] at right
  omega

theorem account {p : Path.Input} {cs : List Path.Frame} {i : Nat} {prev : Path.Frame}
    {old : Balance} (law : Path.OriginalFrom p i cs) (unique : Path.Unique prev)
    (consistent : Uniform old) (fee : Tariff) :
    inputFrom fee i prev old cs + residual fee i prev old cs =
      writesFrom fee i prev cs + (prev.map old).sum := by
  induction cs generalizing prev i old with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨current,tail⟩ := law
    have localBill := balance unique current.1 consistent fee i
    have future := ih tail current.1 (update_uniform consistent fee i prev c)
    rw [inputFrom,residual,writesFrom]
    omega

theorem conservation {xs : List IDs} {cs : List Path.Frame} (legal : Raw.Covers xs cs)
    (fee : Nat → IDs → Nat) :
    input fee cs + residual fee 0 [] initial cs = writesFrom fee 0 [] cs := by
  have good := (Raw.fixed_original (weight:=fun _ => 0)).mpr legal
  exact account good.2 List.Pairwise.nil (fun _ _ _ => rfl) fee

theorem input_le {xs : List IDs} {cs : List Path.Frame} (legal : Raw.Covers xs cs)
    (fee : Nat → IDs → Nat) : input fee cs ≤ writesFrom fee 0 [] cs :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (conservation legal fee))

#print axioms unchanged
#print axioms new_charge
#print axioms balance
#print axioms conservation
#print axioms input_le
end Ticket.Machine.Retirement

