import Trajectory

/-! Coarsening the online controller's tick-by-tick output to query
endpoints. All change fees are computed from consecutive sets. -/
namespace Ticket.Path

def view (fs : List Frame) (j : Nat) : Frame := fs[j]?.getD []

def Within (q : Nat) (ticks : List Frame) :=
  ∀ j, j+1 < ticks.length → (j+1)%q ≠ 0 →
    (view ticks (j+1)).length ≤ (view ticks j).length

theorem view_get {fs : List Frame} {j : Nat} (h : j < fs.length) :
    view fs j = fs[j] := by simp [view,h]

theorem view_succ (C : Frame) (fs : List Frame) (j : Nat) :
    view (C::fs) (j+1) = view fs j := by simp [view]

def state (fs : List Frame) : Nat → Frame
  | 0 => []
  | j+1 => view fs j

def delta (price : Nat → Nat) (prev now : Frame) :=
  ((New prev now).map fun f => (f.map price).sum).sum

def tickWrite (m : Model) (ticks : List Frame) (j : Nat) :=
  delta (m.price j) (state ticks j) (view ticks j)

def tickRead (ticks : List Frame) (j : Nat) := (view ticks j).length

def segment (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => segment f start n + f (start+n)

def tickBuild (m : Model) (ticks : List Frame) :=
  segment (tickWrite m ticks) 0 ticks.length

theorem segment_ext {f g : Nat → Nat} {i j n : Nat}
    (h : ∀ k, k < n → f (i+k) = g (j+k)) :
    segment f i n = segment g j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment,segment,ih (fun k hk => h k (by omega)),h n (by omega)]

theorem segment_add (f : Nat → Nat) (i a b : Nat) :
    segment f i (a+b) = segment f i a + segment f (i+a) b := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    rw [Nat.add_succ,segment,ih,segment]
    simp only [Nat.add_assoc]

theorem segment_head (f : Nat → Nat) (i n : Nat) :
    segment f i (n+1) = f i + segment f (i+1) n := by
  rw [Nat.add_comm n 1,segment_add]
  simp [segment]

theorem segment_range (f : Nat → Nat) (n : Nat) :
    segment f 0 n = ((List.range n).map f).sum := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment,ih,List.range_succ,sum_concat]
    simp

theorem segment_mono {f g : Nat → Nat} {i n : Nat}
    (h : ∀ j, i ≤ j → j < i+n → f j ≤ g j) :
    segment f i n ≤ segment g i n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [segment,segment]
    exact Nat.add_le_add (ih (fun j l u => h j l (by omega))) (h _ (by omega) (by omega))

theorem read_segment (fs : List Frame) :
    segment (tickRead fs) 0 fs.length = reads fs := by
  induction fs with
  | nil => rfl
  | cons C fs ih =>
    have eq : segment (tickRead (C::fs)) 1 fs.length = segment (tickRead fs) 0 fs.length := by
      apply segment_ext
      intro k _
      simp only [tickRead,Nat.add_comm 1 k,Nat.zero_add,view_succ]
    rw [List.length_cons,segment_head,Nat.zero_add,eq,ih]
    rfl

theorem total_from_ticks (m : Model) (ticks : List Frame) (i n : Nat)
    (h : ticks.length = i+n) :
    totalFrom m 1 i (state ticks i) (ticks.drop i) =
    segment (tickWrite m ticks) i n + segment (tickRead ticks) i n := by
  induction n generalizing i with
  | zero =>
    rw [show i = ticks.length by omega,List.drop_length]
    rfl
  | succ n ih =>
    have low : i < ticks.length := by omega
    have rest := ih (i+1) (by omega)
    have cut : ticks.drop i = view ticks i :: ticks.drop (i+1) := by
      rw [view_get low]
      exact List.drop_eq_getElem_cons low
    rw [cut,totalFrom,segment_head,segment_head (tickRead ticks),← state,rest]
    have charges : charge m 1 i (state ticks i) (view ticks i) =
        tickWrite m ticks i + tickRead ticks i := by
      unfold charge tickWrite tickRead delta filePrice
      simp only [Nat.mul_one]
    rw [state,charges]
    omega

theorem total_ticks (m : Model) (ticks : List Frame) :
    total m 1 ticks = tickBuild m ticks + reads ticks := by
  have h := total_from_ticks m ticks 0 ticks.length (by simp)
  rw [read_segment] at h
  exact h

theorem sum_order {α : Type} {p r : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, p x ≤ r x) : (xs.map p).sum ≤ (xs.map r).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨beg,rest⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add beg (ih rest)

theorem sum_elem {α : Type} (p : α → Nat) {x : α} {xs : List α} (here : x ∈ xs) :
    p x ≤ (xs.map p).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp here with rfl|later
    · omega
    · have ok := ih later
      omega

theorem erased_sum (p : Nat → Nat) {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    (xs.map p).sum = p x+((xs.erase x).map p).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : x=y
    · subst y
      simp
    · have tail := ih ((List.mem_cons.mp h).resolve_left eq)
      simp [List.erase_cons,Ne.symm eq,eq,tail,Nat.add_left_comm]

theorem same_cost_le (p : Nat → Nat) {f g : File} (nd : f.Nodup)
    (subset : ∀ x ∈ f, x ∈ g) : (f.map p).sum ≤ (g.map p).sum := by
  induction f generalizing g with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp subset
    rw [List.map_cons,List.sum_cons,erased_sum p here]
    apply Nat.add_le_add_left
    apply ih uniq
    intro y hy
    have ne : y ≠ x := by intro eq; exact miss (eq ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (rest y hy)

theorem delta_indicator (price : Nat → Nat) (prev now : Frame) :
    delta price prev now =
    (now.map fun f => if Seen f prev then 0 else (f.map price).sum).sum := by
  induction now with
  | nil => rfl
  | cons f fs ih =>
    unfold delta New at *
    by_cases h : Seen f prev <;> simp [h] at * <;> exact ih

def matching (price : Nat → Nat) (f g : File) :=
  if Same g f then (g.map price).sum else 0

theorem overlap_bound (price : Nat → Nat) (now added : Frame) (unique : Unique now) :
    (now.map fun f => (added.map (matching price f)).sum).sum ≤
      (added.map fun g => (g.map price).sum).sum := by
  change (now.map fun f => (added.map fun g => matching price f g).sum).sum ≤ _
  rw [exchange]
  apply sum_order
  intro g _
  unfold matching
  rw [row_total g now _ unique]
  split <;> omega

theorem delta_triangle (price : Nat → Nat) (prev mid now : Frame)
    (unique : Unique now) (sets : ∀ f ∈ now, f.Nodup) :
    delta price prev now ≤ delta price prev mid + delta price mid now := by
  rw [delta_indicator price prev now,delta_indicator price mid now]
  refine Nat.le_trans ?_ (Nat.add_le_add_right (overlap_bound price now (New prev mid) unique) _)
  rw [← sum_add]
  apply sum_order
  intro f hf
  by_cases old : Seen f prev
  · simp [old]
  by_cases seen : Seen f mid
  · simp only [old,if_false,seen,if_true,Nat.add_zero]
    obtain ⟨g,hg,eq⟩ := seen
    have missing : ¬Seen g prev := fun hit => old ((Seen.congr eq prev).mpr hit)
    have counted := sum_elem (matching price f) (mem_new.mpr ⟨hg,missing⟩)
    have cost := same_cost_le price (sets f hf) eq.1
    rw [matching,if_pos eq.symm] at counted
    exact Nat.le_trans cost counted
  · simp [old,seen]

theorem complete_view {m : Model} {q i : Nat} {fs : List Frame}
    (ok : Complete m q i fs) {j : Nat} (inside : j < fs.length) :
    FrameOK m q (i+j) (view fs j) := by
  induction fs generalizing i j with
  | nil => contradiction
  | cons C Cs ih =>
    obtain ⟨head,tail⟩ := ok
    cases j with
    | zero => exact head
    | succ j =>
      rw [view_succ,show i+j.succ=i+1+j by omega]
      exact ih tail (by simpa using inside)

theorem frame_of_ticks {m : Model} {ticks : List Frame}
    (ok : Legal m 1 ticks) {j : Nat} (inside : j < ticks.length) :
    FrameOK m 1 j (view ticks j) := by
  simpa using complete_view ok.2.2 inside

theorem tick_count {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal (p.grid q pos) 1 ticks) : ticks.length = p.steps*q := by
  have h := ok.2.1
  simpa [Input.grid] using h.symm

theorem endpoint_valid {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal (p.grid q pos) 1 ticks) {i : Nat} (inside : i < p.steps) :
    OriginalAt p i (state ticks ((i+1)*q)) := by
  have nonzero : 0 < (i+1)*q := Nat.mul_pos (by omega) pos
  generalize eq : (i+1)*q = j
  cases j with
  | zero => omega
  | succ j =>
    have room : j < ticks.length := by
      rw [tick_count ok]
      have le := Nat.mul_le_mul_right q (show i+1 ≤ p.steps by omega)
      omega
    obtain ⟨distinct,live,all⟩ := frame_of_ticks ok room
    rw [state]
    refine ⟨distinct,fun f hf => (live f hf).1,?_⟩
    intro x
    have bound : p.born x ≤ i ↔ p.born x*q < j+1 := by
      rw [← eq,← Nat.div_lt_iff_lt_mul pos,Nat.mul_div_cancel _ pos]
      omega
    rw [bound]
    constructor
    · intro early
      exact all x (by simpa [Input.grid] using early)
    · rintro ⟨f,hf,hx⟩
      have born := (live f hf).2 x hx
      simp only [Input.grid,Nat.mul_one] at born
      omega

theorem build_segment {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal (p.grid q pos) 1 ticks) {i : Nat} (inside : i < p.steps)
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
    obtain ⟨uniq,sets,_⟩ := frame_of_ticks ok current
    rw [segment,Nat.add_succ,state,paid]
    exact Nat.le_trans
      (delta_triangle _ _ (state ticks (i*q+n)) _ uniq (fun f hf => (sets f hf).1))
      (Nat.add_le_add_right (ih (by omega)) _)

theorem read_prefix {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal (p.grid q pos) 1 ticks) (down : Within q ticks)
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

def sampleFrom (q : Nat) (ticks : List Frame) (i : Nat) : Nat → List Frame
  | 0 => []
  | n+1 => state ticks ((i+1)*q) :: sampleFrom q ticks (i+1) n

def sample (q steps : Nat) (ticks : List Frame) := sampleFrom q ticks 0 steps

theorem sample_length (q i n : Nat) (ticks : List Frame) :
    (sampleFrom q ticks i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [sampleFrom,List.length_cons,ih]

theorem sample_ledger {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal (p.grid q pos) 1 ticks) (down : Within q ticks)
    (i n : Nat) (stop : i+n ≤ p.steps) :
    OriginalFrom p i (sampleFrom q ticks i n) ∧
    buildFrom p i (state ticks (i*q)) (sampleFrom q ticks i n) ≤
      segment (tickWrite (p.grid q pos) ticks) (i*q) (n*q) ∧
    reads (sampleFrom q ticks i n)*q ≤ segment (tickRead ticks) (i*q) (n*q) := by
  induction n generalizing i with
  | zero => simp [sampleFrom,OriginalFrom,buildFrom,reads,segment]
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
    (ok : Legal (p.grid q pos) 1 ticks) (down : Within q ticks) :
    Original p (sample q p.steps ticks) ∧
    build p (sample q p.steps ticks) ≤ tickBuild (p.grid q pos) ticks ∧
    reads (sample q p.steps ticks)*q ≤ reads ticks := by
  have h := sample_ledger ok down 0 p.steps (by simp)
  rw [Nat.zero_mul,← tick_count ok,read_segment] at h
  exact ⟨⟨(sample_length q 0 p.steps ticks).symm,h.1⟩,h.2⟩

theorem sample_total {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal (p.grid q pos) 1 ticks) (down : Within q ticks) :
    build p (sample q p.steps ticks) + reads (sample q p.steps ticks)*q ≤
      total (p.grid q pos) 1 ticks := by
  obtain ⟨_,lessWrite,lessRead⟩ := sample_bound ok down
  rw [total_ticks]
  exact Nat.add_le_add lessWrite lessRead

theorem sample_index_from (q i n : Nat) (ticks : List Frame) {j : Nat} (h : j < n) :
    view (sampleFrom q ticks i n) j = state ticks ((i+j+1)*q) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [sampleFrom]
    cases j with
    | zero => rfl
    | succ j =>
      rw [view_succ,ih (i+1) (by omega),show i+1+j = i+j.succ by omega]

theorem sample_endpoint {q steps j : Nat} {ticks : List Frame}
    (pos : 0 < q) (h : j < steps) :
    view (sample q steps ticks) j = view ticks ((j+1)*q-1) := by
  rw [sample,sample_index_from _ _ _ _ h,Nat.zero_add]
  have yes : 0 < (j+1)*q := Nat.mul_pos (by omega) pos
  generalize eq : (j+1)*q = t
  cases t with
  | zero => omega
  | succ t => rfl

theorem tickBuild_range (m : Model) (ticks : List Frame) :
    tickBuild m ticks = ((List.range ticks.length).map (tickWrite m ticks)).sum :=
  segment_range _ _

theorem tickBuild_le {m : Model} {ticks : List Frame} (budget : Nat → Nat)
    (paid : ∀ j, j < ticks.length → tickWrite m ticks j ≤ budget j) :
    tickBuild m ticks ≤ ((List.range ticks.length).map budget).sum := by
  rw [tickBuild_range]
  exact sum_order (fun j h => paid j (List.mem_range.mp h))

theorem sample_scaled {p : Input} {q : Nat} {pos : 0 < q} {ticks : List Frame}
    (ok : Legal ((p.scaled q).grid q pos) 1 ticks) (down : Within q ticks) :
    Original p (sample q p.steps ticks) ∧
    (build p (sample q p.steps ticks) + reads (sample q p.steps ticks))*q ≤
      total ((p.scaled q).grid q pos) 1 ticks := by
  obtain ⟨valid,_,_⟩ := sample_bound ok down
  have main := sample_total ok down
  constructor
  · rw [original_iff] at valid ⊢
    exact valid
  · rw [Nat.add_mul]
    unfold build at *
    rw [scale_build] at main
    exact main

#print axioms Ticket.Path.total_ticks
#print axioms Ticket.Path.delta_triangle
#print axioms Ticket.Path.build_segment
#print axioms Ticket.Path.read_prefix
#print axioms Ticket.Path.sample_endpoint
#print axioms Ticket.Path.sample_bound
#print axioms Ticket.Path.sample_total
#print axioms Ticket.Path.sample_scaled
#print axioms Ticket.Path.tickBuild_le
end Ticket.Path

