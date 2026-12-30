import Compact

/-! A strengthening of the 5 bound. The first nonempty query earns
at least one unit of slack. This will pay for a finite-precision online
rounding of arbitrary real inputs. -/
namespace Ticket.Machine.Saving

/-- During [a,b) all the versions in use arrived simultaneously at a. -/
structure Window (m : Model) (a b : Nat) : Prop where
  nonempty : a < b
  inside : b ≤ m.horizon
  first : ∃ x, m.born x = a
  only : ∀ x, m.born x < b → m.born x = a

theorem lease_only {m : Model} {t : Nat} {s : Clocks} {bs : List Bank} {fresh : IDs}
    (st : State m s t bs) (arr : Arrival m t fresh) (inside : t < m.horizon) :
    let out := advance m t fresh bs
    (cover out).length + debt (t+1) (files out) ≤
      (tag m t fresh bs).marks.length + debt t (files bs) := by
  let a := takeAll t fresh bs
  have plan := st.plan arr
  have cr := plan.assembled (take_backed st.valid) inside
    (emit_changed m t s a) (st.once arr)
  have due := cr.time
  have after := tick_debt (t:=t) (fs:=files (advance m t fresh bs))
    (fun f h => (bank_nonempty cr.state f h).2)
  have before := (take_funds t fresh bs).time
  have money := lease plan
  change debt t (files (advance m t fresh bs)) ≤ ticket a.stacked *
      (a.finish (m.price t) t - t) + debt t a.saved at due
  simp only [cover,List.length_map]
  rw [after]
  exact Nat.le_trans due (by
    change _ ≤ (emit m t (takeAll t fresh bs)).marks.length + _
    unfold a
    omega)

theorem partition_iff {m : Model} {t : Nat} {bs : List Bank}
    (pt : Partition m t bs) (x : Nat) :
    m.born x < t ↔ ∃ f ∈ cover bs, x ∈ f := by
  have all : x ∈ contents (files bs) ↔ m.born x < t := by
    rw [← List.count_pos_iff,pt]
    split <;> simp_all only [Nat.zero_lt_one,Nat.lt_irrefl]
  rw [← all]
  constructor
  · intro h
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp h
    exact ⟨f.xs,List.mem_map.mpr ⟨f,hf,rfl⟩,hx⟩
  · rintro ⟨f,hf,hx⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact contents_mem hg hx

theorem empty_banks {m : Model} {s : Clocks} {t : Nat} {bs : List Bank}
    (st : State m s t bs) (no : ∀ x, t ≤ m.born x) : bs = [] := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have mem : b.main ∈ files (b::bs) := by simp [Bank.files]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (bank_nonempty st.valid _ mem).1
    have old := (partition_iff st.partition x).mpr
      ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,hx⟩
    exact False.elim (Nat.not_lt_of_ge (no x) old)

theorem after_small {m : Model} {a b t : Nat} {s : Clocks} {bs : List Bank}
    {fresh : IDs} (w : Window m a b) (early : t < b)
    (st : State m s t bs) (arr : Arrival m t fresh) (small : (cover bs).length ≤ 1) :
    (cover (advance m t fresh bs)).length ≤ 1 := by
  have count := (one_tick st arr (Nat.lt_of_lt_of_le early w.inside)).count
  by_cases none : fresh = []
  · simp [none,ticket] at count
    rw [none]
    exact Nat.le_trans count small
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ none
    have now := arr.here hx
    have e := w.only x (now ▸ early)
    have empty := empty_banks st (fun y => Nat.le_of_not_gt fun old => by
      have eq := w.only y (by omega)
      omega)
    rw [empty] at count
    simp [cover,ticket,none] at count
    rw [empty]
    simpa only [cover,List.length_map] using count

theorem unique_file {α : Type} {xs : List α} {x y : α} (small : xs.length ≤ 1)
    (hx : x ∈ xs) (hy : y ∈ xs) : x = y := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [List.length_cons] at small
    have nil := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
    subst xs
    exact (List.eq_of_mem_singleton hx).trans (List.eq_of_mem_singleton hy).symm

theorem singleton_reuse {m : Model} {s : Clocks} {t : Nat} {bs after : List Bank}
    (st : State m s t bs) (arr : Arrival m t []) (post : Partition m (t+1) after)
    (small : (cover bs).length ≤ 1) (tiny : (cover after).length ≤ 1)
    (nonempty : ∃ x, m.born x < t) :
    Path.New (cover bs) (cover after) = [] := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨f,hf,_⟩ := (partition_iff st.partition x).mp hx
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g hg
  obtain ⟨gg,notseen⟩ := Path.mem_new.mp hg
  apply notseen
  refine ⟨f,hf,?_,?_⟩
  · intro y gy
    have before := (partition_iff post y).mpr ⟨g,gg,gy⟩
    have no : m.born y ≠ t := by
      intro eq
      have h := arr y
      simp [eq] at h
    obtain ⟨h,hm,yh⟩ := (partition_iff st.partition y).mp (by omega)
    rwa [unique_file small hf hm]
  · intro y fy
    have before := (partition_iff st.partition y).mpr ⟨f,hf,fy⟩
    obtain ⟨h,hm,yh⟩ := (partition_iff post y).mp (by omega)
    rwa [unique_file tiny gg hm]

theorem early_build {m : Model} {a b t : Nat} {s : Clocks} {bs : List Bank}
    {fresh : IDs} (w : Window m a b) (early : t < b)
    (st : State m s t bs) (arr : Arrival m t fresh) (small : (cover bs).length ≤ 1) :
    let out := advance m t fresh bs
    Path.charge m 1 t (cover bs) (cover out) ≤
      (tag m t fresh bs).size + (cover out).length := by
  have step := one_tick st arr (Nat.lt_of_lt_of_le early w.inside)
  have tiny := after_small w early st arr small
  by_cases old : ∃ x, m.born x < t
  · have nil : fresh = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨x,hx⟩ := old
      have yy := arr.here hy
      have ye := w.only y (by omega)
      have xe := w.only x (by omega)
      omega
    subst fresh
    have unchanged := singleton_reuse st arr step.next.partition small tiny old
    dsimp only [Path.charge]
    rw [unchanged]
    simp
  · have empty := empty_banks st (fun x => Nat.le_of_not_gt fun h => old ⟨x,h⟩)
    subst bs
    let c := cover (advance m t fresh [])
    have ids : ∀ f ∈ c, f ⊆ fresh := by
      intro f hf x hx
      have cond := (partition_iff step.next.partition x).mpr ⟨f,hf,hx⟩
      have no : ¬ m.born x < t := fun h => old ⟨x,h⟩
      apply List.count_pos_iff.mp
      rw [arr,if_pos (show m.born x = t by omega)]
      decide
    have newCost : total (total (m.price t)) (Path.New (cover []) c) ≤
        total (m.price t) fresh := by
      have subset := List.filter_sublist (p:=fun f => decide (¬Path.Seen f (cover []))) (l:=c)
      have few := Nat.le_trans subset.length_le tiny
      cases e : Path.New (cover []) c with
      | nil => exact Nat.zero_le _
      | cons f fs =>
        change (Path.New (cover []) c).length ≤ 1 at few
        rw [e,List.length_cons] at few
        have nil := List.eq_nil_of_length_eq_zero (show fs.length = 0 by omega)
        subst fs
        have mem : f ∈ c := (Path.mem_new (prev:=cover []) (now:=c) (f:=f) |>.mp (by rw [e]; exact List.mem_cons_self)).1
        simp only [total_cons,total_nil,Nat.add_zero]
        exact LSM.support (step.frame.2.1 f mem).1
          (fun x hx _ => ⟨ids f mem hx,Nat.le_refl _⟩)
    dsimp only [Path.charge,tag]
    rw [emit_size]
    simp only [Nat.mul_one]
    have bill : Path.filePrice m 1 t = total (m.price t) := by
      funext f
      simp only [Path.filePrice,Nat.mul_one,total]
    rw [bill]
    exact Nat.add_le_add_right newCost _

end Ticket.Machine.Saving
