import CurrentStream

/-! Decisions use only incoming key metadata and head quotations. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Dyadic

theorem update_eq {k l : Schema} (m : Directory) {fresh : IDs}
    (same : ∀ x ∈ fresh, k.key x = l.key x ∧ k.stamp x = l.stamp x) :
    update k m fresh = update l m fresh := by
  induction fresh generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨key,stamp⟩,tail⟩ := List.forall_mem_cons.mp same
    change update k (put k m x) xs = update l (put l m x) xs
    rw [ih _ tail]
    simp only [put,key,stamp]

theorem respond_eq {m : Directory} {f g : Nat → Nat} (c : Cursor) (i : Nat) (fresh : IDs)
    (seen : ∀ x ∈ ids m, f x = g x) :
    respond m c i fresh f = respond m c i fresh g := by
  simp only [respond,refresh_local seen]

theorem step_eq {k l : Schema} {c : Cursor} (i : Nat) {fresh : IDs} {f g : Nat → Nat}
    (ok : Valid k c.live.seen c.directory)
    (same : ∀ x ∈ fresh, k.key x = l.key x ∧ k.stamp x = l.stamp x)
    (seen : ∀ x ∈ c.live.seen ++ fresh, Fresh k (c.live.seen ++ fresh) x → f x = g x) :
    step k c i fresh f = step l c i fresh g ∧
      Valid k (c.live.seen ++ fresh) (step k c i fresh f).1.directory := by
  have updated := ok.update fresh
  refine ⟨?_,updated⟩
  rw [step,step,← update_eq c.directory same]
  apply respond_eq
  intro x hx
  have hit := updated.selected hx
  exact seen x hit.1 hit.2

theorem scan_agree {k : Schema} {xs rem : List IDs} {obs data : Answers}
    (seen : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
      obs i x = data i x) {c : Cursor} {i : Nat} (ok : Valid k c.live.seen c.directory)
    (before : c.live.seen = (xs.take i).flatten) (after : xs.drop i = rem) :
    scan k obs c i rem = scan k data c i rem := by
  induction rem generalizing c i with
  | nil => rfl
  | cons fresh rem ih =>
    have len := congrArg List.length after
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at after
    obtain ⟨head,tail⟩ := List.cons.inj after
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    have now : c.live.seen ++ fresh = arrived xs i := by
      rw [before,row,Fractional.arrived_step inside]
    have current : ∀ x ∈ c.live.seen ++ fresh, Fresh k (c.live.seen ++ fresh) x →
        obs i x = data i x := by rw [now]; exact seen i inside
    obtain ⟨eq,next⟩ := step_eq (k:=k) (l:=k) (fresh:=fresh) i ok
      (by intros; exact ⟨rfl,rfl⟩) current
    rw [scan,scan,← eq]
    apply congrArg (List.cons _)
    exact ih (i:=i+1) (c:=(step k c i fresh (obs i)).1) next now tail

theorem agree {k : Schema} {xs : List IDs} {obs data : Answers}
    (seen : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
      obs i x = data i x) :
    run k xs obs = run k xs data :=
  scan_agree seen (c:=begin) (i:=0) (empty k) rfl List.drop_zero

#print axioms agree
end Ticket.LSM.Current
