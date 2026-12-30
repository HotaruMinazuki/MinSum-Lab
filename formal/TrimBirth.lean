import TrimMaterial

/-! Every new record has to be covered by a newly paid component, even
when the comparison cover can split, duplicate and discard components. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

theorem sub_price (w : Nat → Nat) {xs ys : IDs}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : total w xs ≤ total w ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    have ok : xs ⊆ s++t := by
      intro y hy
      rcases List.mem_append.mp (sub (List.mem_cons_of_mem _ hy)) with hit|last
      · exact List.mem_append_left _ hit
      rcases List.mem_cons.mp last with rfl|yes
      · exact False.elim (no hy)
      · exact List.mem_append_right _ yes
    have tail := ih rest ok
    simp only [total_cons,total_join] at tail ⊢
    omega

theorem flatten_price (w : Nat → Nat) (fs : Path.Frame) :
    total w fs.flatten = total (total w) fs := by
  induction fs <;> simp [*]

variable {q : Nat} {p : Path.Input} {ins : Nat → IDs} {i : Nat}

theorem birth_local (input : Batches p ins) (inside : i<p.steps)
    {prev now : Path.Frame} (old : ∀ f ∈ prev, ∀ x ∈ f, p.born x<i)
    (cover : Path.OriginalAt p i now) :
    total (p.price i) (ins i) ≤ total (total (p.price i)) (Path.New prev now) := by
  rw [← flatten_price]
  have nd : (ins i).Nodup := by
    apply contents_unique
    intro x
    rw [input i inside x]
    split <;> omega
  apply sub_price _ nd
  intro x hx
  have hit := tagged hx
  rw [input i inside x] at hit
  have born : p.born x=i := by split at hit <;> omega
  obtain ⟨f,hf,member⟩ := (cover.2.2 x).mp (Nat.le_of_eq born)
  refine List.mem_flatten.mpr ⟨f,Path.mem_new.mpr ⟨hf,?_⟩,member⟩
  rintro ⟨g,hg,same⟩
  have before := old g hg x (same.1 x member)
  omega

theorem silence {m : Model} {t r n : Nat} (free : ∀ j, j<r → ins (t+j)=[]) :
    placed m ins t (r+n) = placed m ins (t+r) n := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have now := free 0 (by omega)
    have tail := ih (t:=t+1) (fun j hj => by
      rw [show t+1+j=t+(j+1) by omega]
      exact free _ (by omega))
    rw [Nat.succ_add,placed,show ins t = [] by simpa using now,total_nil,Nat.zero_add,tail,
      show t+1+r=t+r.succ by omega]

theorem block (pos : 0<q) (p : Path.Input) (ins : Nat → IDs) (i n : Nat) :
    placed (p.grid q pos) (expand q ins) (i*q) ((n+1)*q) =
    total (p.price i) (ins i) + placed (p.grid q pos) (expand q ins) ((i+1)*q) (n*q) := by
  have free : ∀ j, j<q-1 → expand q ins (i*q+1+j)=[] := by
    intro j hj
    apply expanded_silent
    rw [Nat.add_assoc,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show (n+1)*q = (q-1+n*q)+1 by rw [Nat.succ_mul]; omega,placed,silence free,
    show i*q+1+(q-1)=(i+1)*q by rw [Nat.succ_mul]; omega]
  simp [Path.Input.grid,expand,Nat.mul_div_cancel _ pos]

theorem mandatory_from (pos : 0<q) (input : Batches p ins)
    {prev : Path.Frame} (old : ∀ f ∈ prev, ∀ x ∈ f, p.born x<i)
    {cs : List Path.Frame} (size : i+cs.length ≤ p.steps) (cover : Path.OriginalFrom p i cs) :
    placed (p.grid q pos) (expand q ins) (i*q) (cs.length*q) ≤ Path.buildFrom p i prev cs := by
  induction cs generalizing i prev with
  | nil => simp [placed,Path.buildFrom]
  | cons c cs ih =>
    rw [List.length_cons] at size
    obtain ⟨head,tail⟩ := cover
    have pay := birth_local input (by omega) old head
    have next : ∀ f ∈ c, ∀ x ∈ f, p.born x < i+1 :=
      fun f hf x hx => Nat.lt_succ_of_le ((head.2.2 x).mpr ⟨f,hf,hx⟩)
    rw [List.length_cons,block,Path.buildFrom]
    exact Nat.add_le_add pay (ih next (by omega) tail)

theorem mandatory (pos : 0<q) (input : Batches p ins)
    {cmp : List Path.Frame} (cover : Path.Original p cmp) :
    placed (p.grid q pos) (expand q ins) 0 (p.steps*q) ≤ Path.build p cmp := by
  have paid := mandatory_from pos input (prev:=[]) (by simp) (by rw [← cover.1]; omega) cover.2
  rw [Nat.zero_mul,← cover.1] at paid
  exact paid

theorem separate {xs : List IDs} {w : Nat → Nat → Nat}
    (nz : 0<q) (uniq : valid xs) (pos : Active xs w) (fall : Falling xs w) :
    let p := dynamic xs w fall
    let out := online xs w q
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      score p q out ≤ 4 * Path.build p cmp + 3 * (Path.reads cmp*q) ∧
      Path.build p out ≤ 3 * Path.build p cmp + 2 * (Path.reads cmp*q) := by
  have paid : Positive ((dynamic xs w fall).grid q nz) := by
    intro i hi x hx
    have before : i/q < xs.length := (Nat.div_lt_iff_lt_mul nz).mpr hi
    exact pos _ before _ ((in_universe before).mpr ((Nat.le_div_iff_mul_le nz).mpr hx))
  have feed := dynamic_batches (fall:=fall) uniq
  obtain ⟨ok,all⟩ := grid_four nz feed paid
  have second := (grid_material nz feed paid).2
  refine ⟨dynamic_original.mp ok,?_⟩
  intro cmp covers
  have valid := (dynamic_original (fall:=fall)).mpr covers
  have lo := mandatory nz feed valid
  have a := (all cmp valid).1
  have b := (second cmp valid).1
  unfold score at a b
  exact ⟨Nat.le_trans a (by omega),Nat.le_trans b (by omega)⟩

#print axioms birth_local
#print axioms mandatory
#print axioms separate
end Ticket.Threshold.Changing
