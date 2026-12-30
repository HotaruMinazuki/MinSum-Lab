import Funds

namespace Ticket.Machine

theorem Held.succ {m : Model} {s : Clocks} {t b : Nat} {f : Chunk}
    (h : Held m s t b f) : Held m s (t+1) b f := by
  constructor
  · intro x mem
    obtain ⟨u,r,v⟩ := h.safe x mem
    exact ⟨by omega,r,v⟩
  · exact fun u lo hi => h.worth u (by omega) hi

structure Offer (m : Model) (s : Clocks) (t b : Nat) (f : Chunk) : Prop where
  held : Held m s t b f
  real : f.xs ≠ []
  active : t < f.due
  upper : f.due ≤ b

structure Credited (m : Model) (s : Clocks) (t : Nat)
    (r : Chunk) (old : List Chunk) (next : List Bank) : Prop where
  state : ∀ b ∈ next, Fit m s (t+1) b
  ids : ∀ x, (contents (files next)).count x = r.xs.count x + (contents old).count x
  nominal : mass (files next) = r.mass + mass old
  time : debt t (files next) ≤ ticket r.xs * (r.due-t) + debt t old
  count : (files next).length ≤ ticket r.xs + old.length
  paid : ∃ xs : IDs, total (m.price t) xs ≤ 2*r.mass ∧
            ∀ f ∈ files next, f ∈ old ∨ f.xs = xs

theorem ready_bank {m : Model} {s : Clocks} {t : Nat} {r : Chunk}
    {pre rest : List Chunk} {others : List Bank} {old : List Chunk}
    (nonempty : r.xs ≠ []) (positive : t < r.due)
    (zero : r.mass = 0 → r.due ≤ t+1)
    (held : Held m s t r.due r)
    (supply : ∀ f ∈ pre ++ rest, Offer m s t r.due f)
    (bounded : mass pre ≤ r.mass)
    (ordered : ∀ q ∈ rest, latest pre ≤ q.due)
    (cross : ∀ q ∈ rest, ∃ f ∈ rest, f.due ≤ q.due ∧ r.mass ≤ mass pre + f.mass)
    (br : ∀ b ∈ others, Fit m s (t+1) b)
    (sort : (pre ++ rest ++ files others).Perm old) (stop : t < m.horizon) :
    Credited m s t r old (⟨r,collect pre,rest⟩::others) := by
  have p : ∀ f ∈ pre, Offer m s t r.due f :=
    fun f h => supply f (List.mem_append_left _ h)
  have head : Held m s t r.due (collect pre) := held_many (fun f h => (p f h).held)
  have use : ticket r.xs = 1 := by simp [ticket,nonempty]
  constructor
  · rw [List.forall_mem_cons]
    refine ⟨?_,br⟩
    refine ⟨nonempty,positive,zero,held.succ,head.succ,?_,?_,cross⟩
    · exact upper_latest (fun f h => (p f h).upper)
    · intro f h
      have paid := supply f (List.mem_append_right _ h)
      exact ⟨paid.held.succ,paid.real,ordered f h,paid.upper,paid.active⟩
  · intro x
    rw [← count_facts sort]
    simp [Bank.main,collect,Nat.add_assoc]
  · have eq := total_perm Chunk.mass sort
    simp only [mass,files_cons,total_cons,Bank.main,collect,total_join] at eq ⊢
    omega
  · have eq := total_perm (gap t) sort
    rw [use, Nat.one_mul]
    simp only [debt,files_cons,total_cons,Bank.main,total_join,gap] at eq ⊢
    omega
  · rw [use,← sort.length_eq]
    simp only [files_cons,List.length_cons,List.length_append]
    omega
  · refine ⟨r.xs ++ contents pre,?_,?_⟩
    · have p₁ := held.worth t (Nat.le_refl _) stop
      have p₂ := head.worth t (Nat.le_refl _) stop
      change total (m.price t) (contents pre) ≤ mass pre at p₂
      rw [total_join]
      omega
    · intro f hf
      rcases List.mem_cons.mp hf with eq|used
      · exact Or.inr (by rw [eq]; rfl)
      · refine Or.inl (sort.mem_iff.mp ?_)
        rw [List.append_assoc]
        exact List.mem_append_right _ used

theorem zero_assembly {m : Model} {s : Clocks} {t : Nat} {r : Chunk}
    {bs : List Bank} (clock : r.due = t+1)
    (held : Held m s t r.due r)
    (zero : r.mass = 0)
    (idle : ∀ b ∈ bs, Fit m s (t+1) b) (stop : t < m.horizon) :
    Credited m s t r (files bs) (assemble r [] bs) := by
  rw [assemble,if_pos zero]
  split
  next empty =>
    refine ⟨idle,?_,?_,?_,?_,?_⟩
    · intro x; simp [empty]
    · simp [zero]
    · simp [ticket,empty]
    · simp [ticket,empty]
    · exact ⟨[],by simp, fun f hf => Or.inl hf⟩
  next some =>
    apply ready_bank some (by omega) (by omega) held _ _ _ _ idle _ stop
    · simp
    · simp [mass]
    · simp
    · simp
    · simp

theorem assemble_safe {m : Model} {s : Clocks} {t : Nat} {r : Chunk}
    {fs : List Chunk} {bs : List Bank}
    (stop : t < m.horizon)
    (clock : t < r.due)
    (zero : r.mass = 0 → r.due = t+1 ∧ fs = [])
    (real : 0 < r.mass → r.xs ≠ [])
    (root : Held m s t r.due r)
    (sleep : ∀ b ∈ bs, t < b.root.due)
    (outsideOk : ∀ b ∈ bs, r.due ≤ b.root.due → Fit m s (t+1) b)
    (candidates : 0 < r.mass →
      ∀ f ∈ fs ++ files (takeIn r.due bs), Offer m s t r.due f) :
    Credited m s t r (fs ++ files bs) (assemble r fs bs) := by
  by_cases z : r.mass = 0
  · obtain ⟨due,rfl⟩ := zero z
    rw [List.nil_append]
    -- A zero branch adopts no sleeping banks. They must live at least
    -- one tick, which is exactly the new zero file's deadline.
    have later : ∀ b ∈ bs, r.due ≤ b.root.due := by
      intro b h
      rw [due]
      exact sleep b h
    exact zero_assembly due root z (fun b h => outsideOk b h (later b h)) stop
  · let cs := fs ++ files (takeIn r.due bs)
    let queue := ranked cs
    let p := pack queue r.mass
    have pos := Nat.pos_of_ne_zero z
    have split : (p.1 ++ p.2).Perm cs := by
      change ((pack (ranked cs) r.mass).1 ++ (pack (ranked cs) r.mass).2).Perm cs
      rw [packed_parts]
      exact ranked_perm _
    have sort : (p.1 ++ p.2 ++ files (leave r.due bs)).Perm (fs ++ files bs) := by
      apply (split.append_right _).trans
      unfold cs
      rw [List.append_assoc]
      exact (adopt_perm r.due bs).append_left fs
    rw [assemble,if_neg z]
    exact ready_bank (real pos) clock (fun q => False.elim (z q)) root
      (fun f h => candidates pos f (split.mem_iff.mp h))
      (Nat.le_of_lt (packed_price pos queue)) (packed_order _ (by_due cs))
      (packed_cross _ (by_due cs))
      (fun b hb => outsideOk b (outside.mp hb).1 (Nat.le_of_lt (outside.mp hb).2))
      sort stop

end Ticket.Machine
