import Machine

namespace Ticket.Machine

theorem price_later {m : Model} {t u : Nat} {xs : IDs}
    (born : ∀ x ∈ xs, m.born x ≤ t) (tu : t ≤ u) (stop : u < m.horizon) :
    total (m.price u) xs ≤ total (m.price t) xs :=
  total_mono (fun x hx => m.falling (born x hx) tu stop)

theorem append_bills (f : Nat → Nat) (fs : List Chunk) :
    total f (contents fs) = total (fun q => total f q.xs) fs := by
  induction fs <;> simp [*]

theorem upper_latest {fs : List Chunk} {n : Nat}
    (h : ∀ f ∈ fs, f.due ≤ n) : latest fs ≤ n := by
  induction fs with
  | nil => simp [latest]
  | cons f fs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    have rest := ih b
    rw [latest]
    omega

theorem lower_latest {fs : List Chunk} {f : Chunk} (h : f ∈ fs) :
    f.due ≤ latest fs := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    rw [latest]
    rcases List.mem_cons.mp h with rfl|later
    · omega
    · have bound := ih later
      omega

theorem by_due (fs : List Chunk) :
    (ranked fs).Pairwise (fun f g => f.due ≤ g.due) := by
  have h := List.sorted_mergeSort (le:=key)
    (by intro a b c; simp only [key,decide_eq_true_eq]; omega)
    (by intro a b; simp [key]; omega) fs
  refine List.Pairwise.imp ?_ h
  intro f g test
  simp only [key,decide_eq_true_eq] at test
  omega

theorem ranked_perm (fs : List Chunk) : (ranked fs).Perm fs :=
  List.mergeSort_perm fs key

theorem packed_parts (fs : List Chunk) (b : Nat) :
    (pack fs b).1 ++ (pack fs b).2 = fs := by
  induction fs generalizing b with
  | nil => rfl
  | cons f fs ih =>
    rw [pack]
    split
    · simp [ih]
    · rfl

theorem packed_price {b : Nat} (pos : 0 < b) (fs : List Chunk) :
    mass (pack fs b).1 < b := by
  induction fs generalizing b with
  | nil => exact pos
  | cons f fs ih =>
    rw [pack]
    split
    next low =>
      have rest := ih (b:=b-f.mass) (by omega)
      change f.mass + mass (pack fs (b-f.mass)).1 < b
      omega
    next => exact pos

theorem overflow_price (fs : List Chunk) (b : Nat) {q : Chunk} {qs : List Chunk}
    (hit : (pack fs b).2 = q::qs) : b ≤ mass (pack fs b).1 + q.mass := by
  induction fs generalizing b with
  | nil => contradiction
  | cons f fs ih =>
    rw [pack] at hit ⊢
    by_cases low : f.mass < b
    · simp only [low,if_true] at hit ⊢
      have rest := ih (b-f.mass) hit
      change b ≤ (f.mass + mass (pack fs (b-f.mass)).1) + q.mass
      omega
    · simp only [low,if_false,List.cons.injEq] at hit ⊢
      rw [← hit.1]
      change b ≤ 0 + f.mass
      omega

theorem packed_order {fs : List Chunk} (b : Nat)
    (sorted : fs.Pairwise (fun f g => f.due ≤ g.due)) :
    ∀ q ∈ (pack fs b).2, latest (pack fs b).1 ≤ q.due := by
  have joined : ((pack fs b).1 ++ (pack fs b).2).Pairwise
      (fun f g => f.due ≤ g.due) := by rw [packed_parts]; exact sorted
  intro q hq
  exact upper_latest (fun f hf => (List.pairwise_append.mp joined).2.2 f hf q hq)

theorem packed_cross {fs : List Chunk} (b : Nat)
    (sorted : fs.Pairwise (fun f g => f.due ≤ g.due)) :
    ∀ q ∈ (pack fs b).2, ∃ r ∈ (pack fs b).2,
      r.due ≤ q.due ∧ b ≤ mass (pack fs b).1 + r.mass := by
  have joined : ((pack fs b).1 ++ (pack fs b).2).Pairwise
      (fun f g => f.due ≤ g.due) := by rw [packed_parts]; exact sorted
  have tail := (List.pairwise_append.mp joined).2.1
  intro q hq
  cases eq : (pack fs b).2 with
  | nil => rw [eq] at hq; contradiction
  | cons r rs =>
    rw [eq] at tail hq
    refine ⟨r,by simp,?_,overflow_price fs b eq⟩
    rcases List.mem_cons.mp hq with rfl|h
    · omega
    · exact (List.pairwise_cons.mp tail).1 q h

theorem maturity_perm (t : Nat) (fs : List Chunk) :
    (mature t fs ++ later t fs).Perm fs := List.filter_append_perm _ _

theorem adopt_perm (t : Nat) (bs : List Bank) :
    (files (takeIn t bs) ++ files (leave t bs)).Perm (files bs) := by
  rw [← files_add]
  exact (List.filter_append_perm (early t) bs).flatMap_right _

theorem matured {t : Nat} {f : Chunk} {fs : List Chunk} :
    f ∈ mature t fs ↔ f ∈ fs ∧ f.due ≤ t := by simp [mature,ripe]

theorem future {t : Nat} {f : Chunk} {fs : List Chunk} :
    f ∈ later t fs ↔ f ∈ fs ∧ t < f.due := by simp [later,ripe]

theorem adopted {t : Nat} {b : Bank} {bs : List Bank} :
    b ∈ takeIn t bs ↔ b ∈ bs ∧ b.root.due ≤ t := by simp [takeIn,early]

theorem outside {t : Nat} {b : Bank} {bs : List Bank} :
    b ∈ leave t bs ↔ b ∈ bs ∧ t < b.root.due := by simp [leave,early]

theorem count_facts {fs gs : List Chunk} (p : fs.Perm gs) (x : Nat) :
    (contents fs).count x = (contents gs).count x :=
  (p.flatMap_right Chunk.xs).count_eq x

theorem tick_debt {fs : List Chunk} {t : Nat} (live : ∀ f ∈ fs, t < f.due) :
    fs.length + debt (t+1) fs = debt t fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp live
    have eq := ih rest
    change fs.length+1+((f.due-(t+1))+debt (t+1) fs) = (f.due-t)+debt t fs
    omega

/-- A bundle need not have a positive price nor a positive remaining term. -/
structure Held (m : Model) (s : Clocks) (t barrier : Nat) (f : Chunk) : Prop where
  safe : ∀ x ∈ f.xs, m.born x ≤ t ∧ s.release x ≤ f.due ∧ s.fence x ≤ barrier
  worth : ∀ u, t ≤ u → u < m.horizon → total (m.price u) f.xs ≤ f.mass

theorem empty_held (m : Model) (s : Clocks) (t b d : Nat) :
    Held m s t b ⟨[],0,d⟩ := by
  constructor <;> simp

theorem Held.widen {m : Model} {s : Clocks} {t b n d : Nat} {f : Chunk}
    (h : Held m s t b f) (bn : b ≤ n) (fd : f.due ≤ d) :
    Held m s t n ⟨f.xs,f.mass,d⟩ := by
  refine ⟨?_,h.worth⟩
  intro x mem
  obtain ⟨a,c,e⟩ := h.safe x mem
  exact ⟨a,Nat.le_trans c fd,Nat.le_trans e bn⟩

theorem Held.raise {m : Model} {s : Clocks} {t b n : Nat} {f : Chunk}
    (h : Held m s t b f) (bn : b ≤ n) : Held m s t n f :=
  h.widen bn (Nat.le_refl _)

theorem Held.add {m : Model} {s : Clocks} {t b d : Nat} {f g : Chunk}
    (hf : Held m s t b f) (hg : Held m s t b g)
    (fd : f.due ≤ d) (gd : g.due ≤ d) :
    Held m s t b ⟨f.xs ++ g.xs,f.mass+g.mass,d⟩ := by
  constructor
  · intro x h
    rcases List.mem_append.mp h with a|a
    · exact (hf.widen (Nat.le_refl _) fd).safe x a
    · exact (hg.widen (Nat.le_refl _) gd).safe x a
  · intro u lo hi
    rw [total_join]
    exact Nat.add_le_add (hf.worth u lo hi) (hg.worth u lo hi)

theorem held_many {m : Model} {s : Clocks} {t b : Nat} {fs : List Chunk}
    (h : ∀ f ∈ fs, Held m s t b f) :
    Held m s t b (collect fs) := by
  constructor
  · intro x hx
    obtain ⟨f,hf,xin⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,c,e⟩ := (h f hf).safe x xin
    exact ⟨a,Nat.le_trans c (lower_latest hf),e⟩
  · intro u lo hi
    change total _ (contents fs) ≤ mass fs
    rw [append_bills]
    exact total_mono (fun f hf => (h f hf).worth u lo hi)

/-- Well-formed bank as seen just before tick t. next tick is an allowed
deadline. A zero base with no outsiders lives for one tick only. -/
structure Fit (m : Model) (s : Clocks) (t : Nat) (b : Bank) : Prop where
  real : b.root.xs ≠ []
  endOk : t ≤ b.root.due
  zero : b.root.mass = 0 → b.root.due ≤ t
  base : Held m s t b.root.due b.root
  head : Held m s t b.root.due b.pre
  headDue : b.pre.due ≤ b.root.due
  ext : ∀ f ∈ b.rest, Held m s t b.root.due f ∧ f.xs ≠ [] ∧
        b.pre.due ≤ f.due ∧ f.due ≤ b.root.due ∧ t ≤ f.due
  cross : ∀ f ∈ b.rest, ∃ g ∈ b.rest,
      g.due ≤ f.due ∧ b.root.mass ≤ b.pre.mass + g.mass

theorem Fit.all {m : Model} {s : Clocks} {t : Nat} {b : Bank} (h : Fit m s t b) :
    ∀ f ∈ b.files, Held m s t b.root.due f ∧ f.xs ≠ [] ∧
      f.due ≤ b.root.due ∧ t ≤ f.due := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|rest
  · exact ⟨h.base.add h.head (Nat.le_refl _) h.headDue,
      by simp [Bank.main,h.real],Nat.le_refl _,h.endOk⟩
  · obtain ⟨a,c,_,e,l⟩ := h.ext f rest
    exact ⟨a,c,e,l⟩

end Ticket.Machine
