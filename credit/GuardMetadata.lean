import GuardTotal

/-! Metadata counts along the same integer-grid trajectory as Guarded.certified.
Count descriptors, not the size of the ghost lists of historical row IDs. -/

namespace Ticket.Machine.Guard

def cursor (cut : Nat → Bool) (m : Model) (ins : Nat → IDs) : Nat → List Bank
  | 0 => []
  | t+1 => move cut m.price t (ins t) (cursor cut m ins t)

theorem reachable {m : Model} {ins : Nat → IDs} (cut : Nat → Bool)
    (feed : ∀ t, t < m.horizon → Arrival m t (ins t))
    {t : Nat} (limit : t ≤ m.horizon) :
    ∃ s, Weak m s t (cursor cut m ins t) := by
  induction t with
  | zero => exact ⟨_,weaken (initial m)⟩
  | succ t ih =>
    obtain ⟨s,st⟩ := ih (by omega)
    exact ⟨_,(tick cut st (feed _ limit) limit).next⟩

theorem seen (m : Model) (ins : Nat → IDs) (cut : Nat → Bool)
    {j n : Nat} (inside : j < n) (t : Nat) :
    Path.view (play cut m.price ins t (cursor cut m ins t) n) j =
      cover (cursor cut m ins (t+j+1)) := by
  induction j generalizing t n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [play,Path.view_succ,show t+j.succ+1 = t+1+j+1 by omega]
      exact ih (Nat.lt_of_succ_lt_succ inside) (t+1)

def status (p : Path.Input) (ins : Nat → IDs) (q : Nat) (pos : 0 < q) :=
  cursor (boundary q) (p.grid q pos) (expand q ins)

theorem actual {p : Path.Input} {q i : Nat} (pos : 0 < q)
    (ins : Nat → IDs) (inside : i < p.steps) :
    Path.view (online p ins q pos) i = cover (status p ins q pos ((i+1)*q)) := by
  unfold online
  rw [Path.sample_endpoint pos inside]
  have nonzero : 0 < (i+1)*q := Nat.mul_pos (Nat.zero_lt_succ i) pos
  have small : (i+1)*q ≤ p.steps*q := Nat.mul_le_mul_right q inside
  have h := seen (p.grid q pos) (expand q ins) (boundary q)
    (n:=p.steps*q) (j:=(i+1)*q-1) (by omega) 0
  rw [Nat.zero_add,Nat.sub_add_cancel (by omega)] at h
  exact h

theorem Weak.distinct {m : Model} {s : Clocks} {t : Nat} {bs : List Bank}
    (st : Weak m s t bs) : (contents (files bs)).Nodup := by
  apply contents_unique
  intro x
  have v := st.quota x
  split at v <;> omega

theorem small {p : Path.Input} {q i r : Nat} {ins : Nat → IDs}
    (pos : 0 < q) (feed : Batches p ins) (inside : i < p.steps) (offset : r ≤ q)
    {heads : IDs} (directory : ∀ x, p.born x ≤ i → 0 < p.price i x → x ∈ heads) :
    let bs := status p ins q pos (i*q+r)
    let live := valuable (p.price i)
    (files (sweep live bs)).length ≤ 3*heads.length ∧
    (sweep live bs).length ≤ heads.length ∧
    ((contents (files bs)).filter live).length ≤ heads.length := by
  have tot := Nat.mul_le_mul_right q inside
  rw [Nat.succ_mul] at tot
  obtain ⟨s,st⟩ := reachable (boundary q) (grid_input pos feed)
    (t:=i*q+r) (by change _ ≤ p.steps*q; omega)
  let bs := status p ins q pos (i*q+r)
  let live := valuable (p.price i)
  have selected : ∀ x ∈ contents (files bs), live x = true → x ∈ heads := by
    intro x hx yes
    apply directory x _ (of_decide_eq_true yes)
    have positive := tagged hx
    have cap := st.quota x
    change (contents (files bs)).count x ≤ (if p.born x*q < i*q+r then 1 else 0) at cap
    split at cap
    · rename_i early
      have h : p.born x*q < (i+1)*q := by rw [Nat.succ_mul]; omega
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)
    · omega
  obtain ⟨file,bank,ids⟩ := bound st.distinct selected
  change ((contents (files (sweep live bs))).filter live).length ≤ heads.length at ids
  rw [(removal live bs).rows.length_eq] at ids
  exact ⟨file,bank,ids⟩

theorem file_limit {p : Path.Input} {q i r : Nat} {ins : Nat → IDs}
    (pos : 0 < q) (feed : Batches p ins) (inside : i < p.steps) (offset : r < q)
    {heads : IDs} (directory : ∀ x, p.born x ≤ i → 0 < p.price i x → x ∈ heads) :
    (files (status p ins q pos (i*q+r+1))).length ≤ 3*heads.length+1 := by
  let m := p.grid q pos
  let rows := expand q ins
  let bs := status p ins q pos
  induction r with
  | zero =>
    have limit : i*q < m.horizon := Nat.mul_lt_mul_of_pos_right inside pos
    obtain ⟨_,st⟩ := reachable (boundary q) (grid_input pos feed) (Nat.le_of_lt limit)
    have step := (tick (fun _ => false) (st.trim (boundary q)) (grid_input pos feed _ limit) limit).count
    have same : prepare (boundary q) m.price (i*q) (bs (i*q)) =
        sweep (valuable (p.price i)) (bs (i*q)) := by
      simp [prepare,boundary,m,Path.Input.grid,Nat.mul_div_cancel _ pos]
    have cap : (files (prepare (boundary q) m.price (i*q) (bs (i*q)))).length ≤
        3*heads.length := by
      rw [same]
      exact (small (r:=0) pos feed inside (Nat.zero_le _) directory).1
    have one : ticket (rows (i*q)) ≤ 1 := by unfold ticket; split <;> omega
    exact Nat.le_trans (by simpa only [cover,List.length_map] using step) (Nat.add_le_add cap one)
  | succ r ih =>
    have lim := Nat.mul_le_mul_right q inside
    rw [Nat.succ_mul] at lim
    have here : i*q+(r+1) < m.horizon := by change _ < p.steps*q; omega
    obtain ⟨_,st⟩ := reachable (boundary q) (grid_input pos feed) (Nat.le_of_lt here)
    have step := (tick (boundary q) st (grid_input pos feed _ here) here).count
    have off : (i*q+(r+1))%q ≠ 0 := by
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt offset]
      omega
    have z : ticket (expand q ins (i*q+(r+1))) = 0 := by
      rw [expanded_silent q ins _ off]; decide
    rw [z,Nat.add_zero] at step
    simp only [cover,List.length_map] at step
    exact Nat.le_trans step (ih (by omega))

#print axioms reachable
#print axioms actual
#print axioms small
#print axioms file_limit
end Ticket.Machine.Guard

namespace Ticket.LSM.Guarded
open Machine Machine.Raw

/-- The same unprojected plan used by certified. Each current key,
including keys with tombstones, gives one directory slot. The third
bound counts active row IDs, not the rows of the ghost history. -/
theorem memory {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (u : Raw.valid xs) (fall : Falling xs p)
    {q i : Nat} (pos : 0 < q) (inside : i < xs.length)
    {d : Current.Directory} (directory : Current.Valid k (arrived xs i) d) :
    let a := dynamic xs (down k xs p) (dropping k fall)
    let bs := Guard.status a (Raw.get xs) q pos
    let live := Guard.valuable (down k xs p i)
    (∀ r, r ≤ q →
      (files (Guard.sweep live (bs (i*q+r)))).length ≤ 3*d.size ∧
      (Guard.sweep live (bs (i*q+r))).length ≤ d.size ∧
      ((contents (files (bs (i*q+r)))).filter live).length ≤ d.size) ∧
    (∀ r, r < q → (files (bs (i*q+r+1))).length ≤ 3*d.size+1) ∧
    (Path.view (plan k xs p fall q pos) i).length ≤ 3*d.size+1 := by
  let a := dynamic xs (down k xs p) (dropping k fall)
  have feed : Batches a (Raw.get xs) := dynamic_batches u
  have pick : ∀ x, a.born x ≤ i → 0 < a.price i x → x ∈ Current.ids d := by
    intro x born high
    apply (directory.live ord (arrived_sub xs i) x).mpr
    refine ⟨(in_universe inside).mpr born,?_⟩
    apply Classical.byContradiction
    intro miss
    change 0 < down k xs p i x at high
    simp [down,charge,miss] at high
  have sweep := fun (r : Nat) (h : r ≤ q) => Guard.small pos feed (i:=i) inside h pick
  have count := fun (r : Nat) (h : r < q) => Guard.file_limit pos feed (i:=i) inside h pick
  simp only [Current.ids_size] at sweep count
  refine ⟨sweep,count,?_⟩
  have endAt := Guard.actual (p:=a) (i:=i) pos (Raw.get xs) inside
  change (Path.view (Guard.online a (Raw.get xs) q pos) i).length ≤ _
  rw [endAt,Machine.cover,List.length_map,show (i+1)*q = i*q+(q-1)+1 by
    rw [Nat.succ_mul]; omega]
  exact count (q-1) (by omega)

#print axioms memory
end Ticket.LSM.Guarded
