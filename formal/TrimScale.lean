import TrimLSM
import TSScale

/-! Dilation commutes with clipping, including the correction of an
appointment's credit. Subticks do not create any additional wakes. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dilate

variable {m : Model} {h : Log} {t n k : Nat} {ps : List Pool}

theorem block_mem {x s n : Nat} {b : Tag} (mem : b ∈ Dilate.block x s n) :
    b.1=x ∧ s ≤ b.2 ∧ b.2<s+n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Dilate.block] at mem
    rcases List.mem_cons.mp mem with rfl|old
    · simp
    · obtain ⟨key,lo,hi⟩ := ih old
      exact ⟨key,lo,by omega⟩

theorem slab_height (pos : 0<k) {a b : Mark} (mem : b ∈ slab k a) (w : Nat → Nat) :
    b.height < Scale.price k w b.x ↔ a.height < w a.x := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  have inside := (mint_mem hu).1
  obtain ⟨x,lo,hi⟩ := block_mem inside
  change u.x = a.x at x
  change a.height*k ≤ u.height at lo
  change u.height < a.height*k+k at hi
  rw [← Nat.succ_mul] at hi
  change u.height < w u.x*k ↔ _
  rw [x]
  exact ⟨fun small => (Nat.mul_lt_mul_right pos).mp (Nat.lt_of_le_of_lt lo small),
    fun small => Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right k small)⟩

theorem thin_map (pos : 0<k) (w : Nat → Nat) (js : Log) :
    thin (Scale.price k w) (log k js) = log k (thin w js) := by
  apply filter_log
  intro a b mem
  exact decide_eq_decide.mpr (slab_height pos mem w)

theorem trim_map (pos : 0<k) (w : Nat → Nat) (f : Box) :
    trim (Scale.price k w) (box k f) = box k (trim w f) := by
  simp only [trim,box,thin_map pos]

theorem revise_map (pos : 0<k) (w : Nat → Nat) (p : Pool) :
    revise (Scale.price k w) (pool k p) = pool k (revise w p) := by
  simp only [revise,pool,trim_map pos,List.map_map,Function.comp_def,js,done_log pos,
    log_length,Nat.add_mul,Nat.sub_mul]

theorem cut_map (pos : 0<k) (w : Nat → Nat) (ps : List Pool) :
    cut (Scale.price k w) (ps.map (pool k)) = (cut w ps).map (pool k) := by
  simp only [cut,List.map_map,Function.comp_def,revise_map pos]

theorem cut_stable (ok : OK m h t ps) : cut (m.price t) ps=ps := by
  apply List.map_congr_left (f:=revise (m.price t)) (g:=id) (l:=ps) _ |>.trans (List.map_id _)
  intro p hp
  have exact_box : ∀ f ∈ p.files, trim (m.price t) f=f := by
    intro f hf
    have orig : thin (m.price t) f.jobs = f.jobs := by
      apply List.filter_eq_self.mpr
      intro a ha
      exact decide_eq_true ((((ok p hp).all _ hf).pure.member a ha).2.1)
    simp [trim,orig]
  have rest : p.rest.map (trim (m.price t)) = p.rest := by
    exact (List.map_congr_left (g:=id) (fun f hf =>
      exact_box f (List.mem_cons_of_mem _ hf))).trans (List.map_id _)
  simp [revise,exact_box _ List.mem_cons_self,rest]

theorem after_action {xs : IDs} (st : Inv m t h ps) (input : Arrival m t xs)
    (stop : t<m.horizon) (pos : Positive m) :
    let z := execute (m.price t) t xs ps
    Action m h t xs ps z ∧ After t z.pools := by
  have nd : (xs++ids (fs ps)).Nodup := by
    apply contents_unique
    intro x
    rw [st.counted input x]
    split <;> omega
  have alive : xs ≠ [] → 0 < total (m.price t) xs := by
    intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.lt_of_lt_of_le (pos t stop x (Nat.le_of_eq (input.here hx))) (total_mem _ hx)
  have first := accept_ok st.past input stop st.fit nd alive
  obtain ⟨second,later⟩ := wake_ok first.fit stop (first.unique nd)
  exact ⟨first.then second,later⟩

theorem quiet_drive {w : Nat → Nat → Nat} {ins : Nat → IDs}
    (quiet : Quiet (t+n) ps)
    (silent : ∀ j, t ≤ j → j<t+n → ins j=[] ∧ cut (w j) ps=ps) (r : Nat) :
    drive w ins t ps (n+r) = List.replicate n (output (fs ps)) ++
      drive w ins (t+n) ps r := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have still : Quiet (t+1) ps := by intro p hp; have := quiet p hp; omega
    obtain ⟨none,same⟩ := silent t (Nat.le_refl _) (by omega)
    rw [Nat.succ_add,drive,none,same,idle _ still,List.replicate_succ,List.cons_append]
    have eq : t+(n+1)=t+1+n := by omega
    rw [eq] at quiet ⊢
    exact congrArg (List.cons _) (ih quiet (fun j lo hi => silent j (by omega) (by omega)))

#print axioms cut_map
#print axioms cut_stable
#print axioms quiet_drive
end Ticket.Threshold.Changing
