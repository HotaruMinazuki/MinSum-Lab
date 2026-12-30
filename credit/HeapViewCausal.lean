import HeapViewPrecision

/-! Exact prefix causality including the traversal order. This proof
compares the finite states directly, independent of the reference order. -/
namespace Ticket.Dyadic.Quick
open Machine Machine.Raw Machine.Leftist.View

def Match : Mode → Mode → IDs → Prop
  | none,none,_ => True
  | some k,some l,u => LSM.Match k l u
  | _,_,_ => False

theorem fill_eq {u : IDs} {f g : Nat → Nat} (same : ∀ x ∈ u, f x = g x)
    (a : Cached.Table) : Cached.fill u f a = Cached.fill u g a := by
  induction u generalizing a with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp same
    change Cached.fill u f (a.insert x (f x)) = Cached.fill u g (a.insert x (g x))
    rw [eq,ih tail]

theorem refresh_eq {u : IDs} {f g : Nat → Nat} (same : ∀ x ∈ u, f x = g x)
    (a : Cached.Cache) (i : Nat) : Cached.refresh a i u f = Cached.refresh a i u g := by
  have fees : ∀ x ∈ u,
      Cached.restrict a (Cached.request i u) f x = Cached.restrict a (Cached.request i u) g x := by
    intro x hx
    simp only [Cached.restrict,same x hx]
  simp only [Cached.refresh,fill_eq fees]

theorem adjusted_eq {k l : Mode} {u : IDs} (keys : Match k l u)
    (a : Cached.Cache) (i : Nat) (f : Nat → Nat) :
    Cached.adjusted k u (Cached.lookup (Cached.refresh a i u f)) =
    Cached.adjusted l u (Cached.lookup (Cached.refresh a i u f)) := by
  cases k with
  | none => cases l with
    | none => rfl
    | some _ => contradiction
  | some k => cases l with
    | none => contradiction
    | some l =>
      funext x
      by_cases hx : x ∈ u
      · simp only [Cached.adjusted,LSM.fresh_eq (k:=k) (l:=l) keys hx]
      · simp only [Cached.adjusted,Cached.lookup,Cached.refresh_get,if_neg hx]
        split <;> split <;> rfl

theorem exposed {c : Leftist.Controller} {i : Nat} (ok : Leftist.Good i c) :
    ∀ f ∈ expose c.stack, f ⊆ c.seen := by
  intro f hf x hx
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ((expose_perm c.stack).subset hf)
  have member : x ∈ contents (files (Leftist.banks c.stack)) :=
    List.mem_flatMap.mpr ⟨g,hg,hx⟩
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member) (ok.holds.usage x))

theorem step_match {c : Cursor} {i : Nat} {fresh : IDs} {k l : Mode} {f g : Nat → Nat}
    (ok : Leftist.Good i c.live) (nd : (c.live.seen ++ fresh).Nodup)
    (keys : Match k l (c.live.seen ++ fresh)) (same : ∀ x ∈ c.live.seen ++ fresh, f x = g x) :
    step k c i fresh f = step l c i fresh g ∧
    Leftist.Good (i+1) (step k c i fresh f).live := by
  let fees := Cached.adjusted k (c.live.seen ++ fresh) (Cached.lookup (materialize c i fresh f))
  have next := (Leftist.next_eq ok nd fees).2
  refine ⟨?_,next⟩
  have prices : materialize c i fresh f = materialize c i fresh g := refresh_eq same c.cache i
  have adjust : Cached.adjusted k (c.live.seen ++ fresh) (Cached.lookup (materialize c i fresh f)) =
      Cached.adjusted l (c.live.seen ++ fresh) (Cached.lookup (materialize c i fresh f)) :=
    adjusted_eq keys c.cache i f
  rw [step,step,← prices]
  cases k with
  | none => cases l with
    | none => rfl
    | some _ => contradiction
  | some k => cases l with
    | none => contradiction
    | some l =>
      have slots := LSM.evolved_eq (k:=k) (l:=l) (u:=c.live.seen ++ fresh) keys (exposed next) c.slots
      simp only [decideStep,← adjust]
      change Heaped.Cursor.mk (Leftist.next c.live i fresh fees) _ _ =
          Heaped.Cursor.mk (Leftist.next c.live i fresh fees) _ _
      exact congrArg (Heaped.Cursor.mk _ _) slots

theorem display_match {k l : Mode} {u : IDs} (ok : Match k l u) (c : Cursor) :
    display k c = display l c := by
  cases k <;> cases l <;> first | rfl | contradiction

theorem scan_causal {k l : Mode} {xs ys : List IDs} {obs data : Answers}
    {c : Cursor} {i n : Nat} (ok : Leftist.Good i c.live)
    (u : (c.live.seen ++ xs.flatten).Nodup)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (keys : ∀ j, j < n → Match k l (c.live.seen ++ arrived xs j))
    (seen : ∀ j, j < n → ∀ x ∈ c.live.seen ++ arrived xs j, obs (i+j) x = data (i+j) x) :
    (scan k obs c i xs).take n = (scan l data c i ys).take n := by
  induction n generalizing xs ys c i with
  | zero => simp only [List.take_zero]
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases ys with
      | nil => contradiction
      | cons b ys =>
        rw [List.take_succ_cons,List.take_succ_cons] at same
        obtain ⟨rfl,tail⟩ := List.cons.inj same
        obtain ⟨now,later⟩ := Leftist.split_ids u
        have key : Match k l (c.live.seen ++ a) := by
          simpa only [arrived,List.take_succ_cons,List.take_zero,List.flatten_cons,
            List.flatten_nil,List.append_nil] using keys 0 (Nat.zero_lt_succ _)
        have input : ∀ x ∈ c.live.seen ++ a, obs i x = data i x := by
          simpa only [arrived,List.take_succ_cons,List.take_zero,List.flatten_cons,
            List.flatten_nil,List.append_nil,Nat.add_zero] using seen 0 (Nat.zero_lt_succ _)
        obtain ⟨eq,good⟩ := step_match ok now key input
        have moreKeys : ∀ j, j < n → Match k l ((c.live.seen ++ a) ++ arrived xs j) := by
          intro j hj
          simpa only [arrived,List.take_succ_cons,List.flatten_cons,List.append_assoc]
            using keys (j+1) (Nat.succ_lt_succ hj)
        have moreRows : ∀ j, j < n → ∀ x ∈ (c.live.seen ++ a) ++ arrived xs j,
            obs (i+1+j) x = data (i+1+j) x := by
          intro j hj
          rw [Nat.add_right_comm]
          simpa only [arrived,List.take_succ_cons,List.flatten_cons,List.append_assoc,Nat.add_assoc]
            using seen (j+1) (Nat.succ_lt_succ hj)
        have rest := ih (xs:=xs) (ys:=ys) (c:=step k c i a (obs i)) (i:=i+1)
          good later (Nat.le_of_succ_le_succ lh) (Nat.le_of_succ_le_succ rh)
          tail moreKeys moreRows
        simp only [scan,List.take_succ_cons,← eq,display_match key,rest]

theorem causal {k l : Mode} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : Raw.valid xs) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (output k xs obs).take n = (output l ys data).take n := by
  apply scan_causal (c:=begin) Leftist.start_good u lh rh same keys
  intro i hi
  rw [Nat.zero_add]
  exact seen i hi

#print axioms step_match
#print axioms scan_causal
#print axioms causal
end Ticket.Dyadic.Quick

