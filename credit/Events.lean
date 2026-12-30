import Potential

namespace Ticket.Machine.Jump
open Scale

theorem earliest_after {cap u : Nat} {fs : List Chunk}
    (lim : u ≤ cap) (wait : ∀ f ∈ fs, u ≤ f.due) : u ≤ earliest cap fs := by
  induction fs with
  | nil => exact lim
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp wait
    have := ih tail
    rw [earliest]
    omega

theorem wait_files {u : Nat} {bs : List Bank} (q : Quiet u bs) :
    ∀ f ∈ files bs, u ≤ f.due := by
  intro f hf
  obtain ⟨b,hb,whereIn⟩ := List.mem_flatMap.mp hf
  rcases List.mem_cons.mp whereIn with rfl|mem
  · exact (q b hb).1
  · exact (q b hb).2 _ mem

theorem span_at_least {d t n : Nat} {bs : List Bank}
    (lim : d ≤ n) (q : Quiet (t+d) bs) : d ≤ span t n bs := by
  have low := earliest_after (Nat.add_le_add_left lim t) (wait_files q)
  unfold span
  omega

theorem span_pos {t n : Nat} {bs : List Bank} (more : 0 < n) :
    0 < span t n bs ↔ Quiet (t+1) bs :=
  ⟨fun h => weaken (span_quiet h) (by omega),fun q => span_at_least more q⟩

theorem span_zero {t n : Nat} {bs : List Bank} (busy : ¬ Quiet (t+1) bs) :
    span t n bs = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  exact busy (weaken (span_quiet h) (by omega))

theorem span_future {d t n : Nat} {bs : List Bank} (lim : d ≤ n) :
    span (t+d) (n-d) bs = span t n bs-d := by
  unfold span
  rw [show t+d+(n-d) = t+n by omega]
  omega

theorem span_ends {t n : Nat} {bs : List Bank} (inside : span t n bs < n) :
    ¬ Quiet (t+span t n bs+1) bs := by
  intro h
  rw [Nat.add_assoc] at h
  have bad := span_at_least inside h
  omega

theorem span_tail (t n : Nat) (b : Bank) (bs : List Bank) :
    span t n (b::bs) ≤ span t n bs := by
  by_cases pos : 0 < span t n (b::bs)
  · have q := span_quiet pos
    exact span_at_least (span_le _ _ _) (fun a ha => q a (List.mem_cons_of_mem _ ha))
  · omega

theorem front_later {t t' : Nat} {bs : List Bank} (head : Front t bs) (order : t ≤ t') :
    Front t' bs := by
  obtain ⟨b,r,rfl,leaf,soon⟩ := head
  exact ⟨b,r,rfl,leaf,soon.imp_left (fun due => Nat.le_trans due order)⟩

def Clash (t n : Nat) (bs : List Bank) :=
  span t n bs = n ∨ Critical (t+span t n bs) bs

theorem competing {t n : Nat} {b : Bank} {rest : List Bank}
    (byThen : t+span t n rest ≤ b.root.due)
    (roots : ∀ a ∈ rest, b.root.due < a.root.due) :
    Clash t n (b::rest) := by
  unfold Clash
  have lim := span_le t n (b::rest)
  have order := span_tail t n b rest
  by_cases full : span t n (b::rest) = n
  · exact Or.inl full
  · right
    have inside : span t n (b::rest) < n := by omega
    by_cases due : b.root.due ≤ t + span t n (b::rest)
    · right
      refine ⟨b,rest,rfl,due,?_⟩
      intro q
      rw [Nat.add_assoc] at q
      have := span_at_least inside q
      omega
    · left
      refine ⟨span_ends inside,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · omega
      · exact Nat.lt_trans (Nat.lt_of_not_ge due) (roots _ mem)

def Near (p : Nat → Nat) (t n : Nat) (bs : List Bank) :=
  ∃ b rest, bs = b::rest ∧ b.root.due ≤ t ∧ b.rest = [] ∧ Quiet (t+1) rest ∧
    span t n rest ≤ total p b.main.xs

theorem busy_head {t : Nat} {b : Bank} {rest : List Bank} (due : b.root.due ≤ t) :
    ¬ Quiet (t+1) (b::rest) := by
  intro q
  exact Nat.not_le_of_gt (q b List.mem_cons_self).1 due

theorem near_clash {t n : Nat} {p : Nat → Nat} {bs : List Bank}
    (more : 0 < n) (last : Near p t n bs)
    (noDrop : rank bs ≤ rank (execute t p [] bs)) :
    Clash (t+1) (n-1) (execute t p [] bs) := by
  obtain ⟨b,rest,rfl,due,leaf,idle,short⟩ := last
  have busy : ¬ Quiet (t+1) (b::rest) := busy_head due
  have h := unchanged busy noDrop
  have active : 0 < span t n rest := (span_pos more).mpr idle
  have take := isolated due leaf idle
  have weight : (takeAll t [] (b::rest)).weight p = total p b.main.xs := by rw [take]; rfl
  have keep : (takeAll t [] (b::rest)).idle = rest := by rw [take]
  let a := takeAll t [] (b::rest)
  change (a.weight p = 0 ∧ _) ∨
    (execute t p [] (b::rest) = single a.out (a.weight p) (t+a.weight p)::a.idle ∧
      ∀ c ∈ a.idle, t+a.weight p < c.root.due) at h
  rcases h with ⟨zero,_⟩|⟨eq,roots⟩
  · have no : a.weight p ≠ 0 := by unfold a; rw [weight]; omega
    contradiction
  · rw [eq]
    apply competing _ roots
    change t+1+span (t+1) (n-1) (takeAll t [] (b::rest)).idle ≤
      t+(takeAll t [] (b::rest)).weight p
    rw [keep,weight,span_future (show 1 ≤ n from more)]
    omega

theorem archive_critical {t n : Nat} {xs : IDs} {rest : List Bank}
    (real : xs ≠ []) (more : span t n rest < n) :
    Critical (t+span t n rest) (archive (t+span t n rest) xs rest) := by
  rw [archive,if_neg real]
  exact Or.inr ⟨_,_,rfl,Nat.le_refl _,span_ends more⟩

theorem rotations_near {t n : Nat} {p : Nat → Nat} {xs : IDs} {rest : List Bank}
    {w : Nat} (amount : total p xs = w) (wp : 0 < w)
    (start : 0 < span t n rest) :
    let k := (span t n rest-1)/w
    Near p (t+k*w) (n-k*w) (single xs w (t+k*w)::rest) := by
  let d := span t n rest
  let k := (d-1)/w
  have within : k*w ≤ d-1 := Nat.div_mul_le_self _ _
  have lim : d ≤ n := span_le _ _ _
  have beyond : d-1 < (k+1)*w := (Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self _)
  refine ⟨_,_,rfl,Nat.le_refl _,rfl,?_,?_⟩
  · change Quiet (t+k*w+1) rest
    exact weaken (span_quiet start) (by change t+k*w+1 ≤ t+d; unfold d at *; omega)
  · change span (t+k*w) (n-k*w) rest ≤ total p (single xs w (t+k*w)).main.xs
    rw [single_ids,amount,span_future (show k*w ≤ n by omega)]
    rw [Nat.succ_mul] at beyond
    change d-k*w ≤ w
    omega

end Ticket.Machine.Jump

