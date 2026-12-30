import GuardMargin

/-! Grid sampling only uses membership of positively priced records and uniqueness
of each surviving file. A retired row with permanent zero price need never return. -/

namespace Ticket.Path.Sparse
open Machine.Guard

structure Supported (m : Model) (ticks : List Frame) : Prop where
  count : ticks.length = m.horizon
  each : ∀ j, j < ticks.length → Demand m j (view ticks j)

def Required (p : Input) (i : Nat) (A : Frame) :=
  Unique A ∧ (∀ f ∈ A, f.Nodup ∧ ∀ x ∈ f, p.born x ≤ i) ∧
  ∀ x, p.born x ≤ i → 0 < p.price i x → ∃ f ∈ A, x ∈ f

def ValidFrom (p : Input) (i : Nat) : List Frame → Prop
  | [] => True
  | c::cs => Required p i c ∧ ValidFrom p (i+1) cs

def Accepted (p : Input) (fs : List Frame) :=
  p.steps = fs.length ∧ ValidFrom p 0 fs

theorem tick_count {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) : ticks.length = p.steps*q := ok.count

theorem endpoint_valid {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) {i : Nat} (inside : i < p.steps) :
    Required p i (state ticks ((i+1)*q)) := by
  have nonzero : 0 < (i+1)*q := Nat.mul_pos (by omega) pos
  generalize eq : (i+1)*q = j
  cases j with
  | zero => omega
  | succ j =>
    have room : j < ticks.length := by
      rw [tick_count ok]
      have le := Nat.mul_le_mul_right q (show i+1 ≤ p.steps by omega)
      omega
    obtain ⟨distinct,live,all⟩ := ok.each _ room
    have time : j/q = i := by
      rw [Nat.succ_mul] at eq
      have form : j = i*q+(q-1) := by omega
      rw [form,Nat.mul_comm i q,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),Nat.add_zero]
    have bound (x : Nat) : p.born x ≤ i ↔ p.born x*q < j+1 := by
      rw [← eq,← Nat.div_lt_iff_lt_mul pos,Nat.mul_div_cancel _ pos]
      omega
    rw [state]
    refine ⟨distinct,fun f hf => ⟨(live f hf).1,?_⟩,?_⟩
    · intro x hx
      exact (bound x).mpr (Nat.lt_succ_of_le ((live f hf).2 x hx))
    · intro x early price
      apply all x (Nat.le_of_lt_succ ((bound x).mp early))
      simpa only [Input.grid,time] using price

theorem build_segment {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) {i : Nat} (inside : i < p.steps)
    (n : Nat) (upto : n ≤ q) :
    delta (p.price i) (state ticks (i*q)) (state ticks (i*q+n)) ≤
      segment (tickWrite (p.grid q pos) ticks) (i*q) n := by
  induction n with
  | zero =>
    rw [Nat.add_zero,segment,delta_indicator]
    apply Nat.le_of_eq
    apply sum_zero
    intro f hf
    have seen : Seen f (state ticks (i*q)) := ⟨f,hf,Same.refl f⟩
    simp [seen]
  | succ n ih =>
    have within : n < q := by omega
    have current : i*q+n < ticks.length := by
      rw [tick_count ok]
      have le := Nat.mul_le_mul_right q (show i+1 ≤ p.steps by omega)
      rw [Nat.succ_mul] at le
      omega
    have time : (i*q+n)/q = i := by
      rw [Nat.mul_comm i q,Nat.mul_add_div pos,Nat.div_eq_of_lt within,Nat.add_zero]
    have paid : tickWrite (p.grid q pos) ticks (i*q+n) =
        delta (p.price i) (state ticks (i*q+n)) (view ticks (i*q+n)) := by
      simp only [tickWrite,Input.grid,time]
    obtain ⟨uniq,sets,_⟩ := ok.each _ current
    rw [segment,Nat.add_succ,state,paid]
    exact Nat.le_trans
      (delta_triangle _ _ (state ticks (i*q+n)) _ uniq (fun f hf => (sets f hf).1))
      (Nat.add_le_add_right (ih (by omega)) _)

theorem read_prefix {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) (down : Within q ticks)
    {i : Nat} (inside : i < p.steps) (n : Nat) (upto : n ≤ q) :
    (state ticks (i*q+n)).length*n ≤ segment (tickRead ticks) (i*q) n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have within : n < q := by omega
    have current : i*q+n < ticks.length := by
      rw [tick_count ok]
      have le := Nat.mul_le_mul_right q (show i+1 ≤ p.steps by omega)
      rw [Nat.succ_mul] at le
      omega
    have prev := ih (by omega)
    have budget : (view ticks (i*q+n)).length*n ≤ segment (tickRead ticks) (i*q) n := by
      cases n with
      | zero => simp
      | succ k =>
        have remainder : (i*q+k+1)%q ≠ 0 := by
          rw [Nat.add_assoc,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt within]
          omega
        rw [Nat.add_succ] at prev ⊢
        rw [state] at prev
        exact Nat.le_trans (Nat.mul_le_mul_right _ (down (i*q+k) current remainder)) prev
    rw [segment,Nat.add_succ,state,Nat.mul_succ]
    exact Nat.add_le_add_right budget _

theorem sample_ledger {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) (down : Within q ticks)
    (i n : Nat) (stop : i+n ≤ p.steps) :
    ValidFrom p i (sampleFrom q ticks i n) ∧
    buildFrom p i (state ticks (i*q)) (sampleFrom q ticks i n) ≤
      segment (tickWrite (p.grid q pos) ticks) (i*q) (n*q) ∧
    reads (sampleFrom q ticks i n)*q ≤ segment (tickRead ticks) (i*q) (n*q) := by
  induction n generalizing i with
  | zero => simp [sampleFrom,ValidFrom,buildFrom,reads,segment]
  | succ n ih =>
    have inside : i < p.steps := by omega
    have first := endpoint_valid ok inside
    obtain ⟨legal,subwrite,subread⟩ := ih (i+1) (by omega)
    have currentWrite := build_segment ok inside q (Nat.le_refl q)
    have currentRead := read_prefix ok down inside q (Nat.le_refl q)
    rw [← Nat.succ_mul i q] at currentWrite currentRead
    rw [sampleFrom,show n.succ*q = q+n*q by rw [Nat.succ_mul,Nat.add_comm]]
    rw [segment_add,segment_add (tickRead ticks),← Nat.succ_mul i q]
    refine ⟨⟨first,legal⟩,?_,?_⟩
    · exact Nat.add_le_add currentWrite subwrite
    · rw [show reads (state ticks ((i+1)*q)::sampleFrom q ticks (i+1) n) =
          (state ticks ((i+1)*q)).length + reads (sampleFrom q ticks (i+1) n) by rfl,
          Nat.add_mul]
      exact Nat.add_le_add currentRead subread

theorem sample_bound {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) (down : Within q ticks) :
    Accepted p (sample q p.steps ticks) ∧
    build p (sample q p.steps ticks) ≤ tickBuild (p.grid q pos) ticks ∧
    reads (sample q p.steps ticks)*q ≤ reads ticks := by
  have h := sample_ledger ok down 0 p.steps (by simp)
  rw [Nat.zero_mul,← tick_count ok,read_segment] at h
  exact ⟨⟨(sample_length q 0 p.steps ticks).symm,h.1⟩,h.2⟩

theorem sample_total {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Supported (p.grid q pos) ticks) (down : Within q ticks) :
    build p (sample q p.steps ticks) + reads (sample q p.steps ticks)*q ≤
      total (p.grid q pos) 1 ticks := by
  obtain ⟨_,lessWrite,lessRead⟩ := sample_bound ok down
  rw [total_ticks]
  exact Nat.add_le_add lessWrite lessRead

#print axioms endpoint_valid
#print axioms sample_bound
#print axioms sample_total
end Ticket.Path.Sparse
