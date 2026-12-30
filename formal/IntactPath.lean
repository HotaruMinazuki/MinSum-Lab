import IntactScan
import TSCDriver

namespace Ticket.Threshold.IntactScan
open Machine Machine.Raw

theorem flatten (s : Store) : s.frame.flatten=ids s.parts := by
  simp [Store.frame,output,ids,List.flatMap_def]

theorem inherited {s r : Store} {w : Nat → Nat} {t : Nat} {batch : IDs}
    (eq : (advance w t batch s).store=r)
    (nd : (batch++s.frame.flatten).Nodup)
    (perm : r.frame.flatten.Perm (batch++s.frame.flatten)) :
    Whole.Coarsens (batch::s.frame) r.frame := by
  intro f hf ne
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  let P : IDs → Prop := fun g => x ∈ g → f ⊆ g
  have closed : Closed P := by
    refine ⟨by simp [P],?_⟩
    intro a b ha hb mem
    rcases List.mem_append.mp mem with left|right
    · exact fun _ h => List.mem_append_left _ (ha left h)
    · exact fun _ h => List.mem_append_right _ (hb right h)
  have initial : ∀ g ∈ batch::s.frame, P g := by
    intro g hg h
    have same := Whole.intersect (A:=batch::s.frame) (by simpa only [List.flatten_cons] using nd)
      hf hg hx h
    exact same ▸ List.Subset.refl _
  have all : Each P s.parts := fun g hg =>
    initial _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
  have now := tick (t:=t) (w:=w) closed (initial _ List.mem_cons_self) all
  rw [eq] at now
  have contains : x ∈ (batch::s.frame).flatten := List.mem_flatten.mpr ⟨_,hf,hx⟩
  rw [List.flatten_cons] at contains
  obtain ⟨g,hg,present⟩ := List.mem_flatten.mp (perm.mem_iff.mpr contains)
  refine ⟨g,hg,?_⟩
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  exact now b hb present

theorem single {m : Model} {s : Store} {h : Log} {batch : IDs} {t : Nat}
    (st : Stable m t h s) (arr : Arrival m t batch) (stop : t<m.horizon)
    (static : Static m) :
    let next := advance (m.price t) t batch s
    Stable m (t+1) (h++next.charges) next.store ∧
      Whole.Merge s.frame batch next.store.frame := by
  let r := (advance (m.price t) t batch s).store
  have now := (advance_ok st arr stop static).state
  have perm : r.frame.flatten.Perm (batch++s.frame.flatten) := by
    rw [flatten,flatten]
    apply List.perm_iff_count.mpr
    exact fun x => (now.partition x).trans (st.counted arr x).symm
  have nd : (batch++s.frame.flatten).Nodup := by
    rw [flatten]
    apply contents_unique
    intro x
    rw [st.counted arr]
    split <;> omega
  have pos : ∀ f ∈ fs r.pools, f.ids ≠ [] := by
    intro f hf
    obtain ⟨_,_,_,ok⟩ := now.fit.boxes f hf
    exact ok.not_empty
  have real : ∀ f ∈ r.parts, f.ids ≠ [] := by
    unfold Store.parts
    split
    · exact pos
    · exact List.forall_mem_cons.mpr ⟨by assumption,pos⟩
  refine ⟨now,inherited rfl nd perm,?_,perm⟩
  intro xs hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  exact real f hf

variable {xs : List IDs} {w : Nat → Nat} {q t n : Nat}

theorem reached {m : Model} {ins : Nat → IDs} {s : Store} {h : Log}
    (st : Stable m t h s) (fix : ∀ i, m.price i=w)
    (arr : ∀ j, j<m.horizon → Arrival m j (ins j))
    (stop : t+n ≤ m.horizon) :
    ∃ l, Stable m (t+n) l (Cursor.finish w ins t s n) := by
  induction n generalizing t s h with
  | zero => exact ⟨h,st⟩
  | succ n ih =>
    have it : t<m.horizon := by omega
    have step := (single st (arr _ it) it (fun i j => (fix i).trans (fix j).symm)).1
    rw [fix t] at step
    rw [Cursor.finish,show t+n.succ=t+1+n by omega]
    exact ih step (by omega)

theorem blanks {m : Model} {ins : Nat → IDs} {s : Store} {h : Log}
    {A : Path.Frame} {batch : IDs}
    (st : Stable m t h s) (fix : ∀ i, m.price i=w)
    (arr : ∀ j, j<m.horizon → Arrival m j (ins j))
    (stop : t+n ≤ m.horizon) (blank : ∀ j, t≤j → j<t+n → ins j=[])
    (first : Whole.Merge A batch s.frame) :
    Whole.Merge A batch (Cursor.finish w ins t s n).frame := by
  induction n generalizing t s h with
  | zero => exact first
  | succ n ih =>
    have it : t<m.horizon := by omega
    have step := single st (arr _ it) it (fun i j => (fix i).trans (fix j).symm)
    rw [fix t,blank t (Nat.le_refl _) (by omega)] at step
    rw [Cursor.finish,blank t (Nat.le_refl _) (by omega)]
    exact ih step.1 (by omega) (fun j hj hj' => blank j (by omega) (by omega))
      (first.blank step.2)

theorem interval (pos : 0<q) (u : valid xs) (inside : n < xs.length) :
    Whole.Merge (Cursor.point xs w q n).frame (Raw.get xs n) (Cursor.point xs w q (n+1)).frame := by
  let m := (fixed xs w).grid q pos
  let ins := expand q (Raw.get xs)
  have arr : ∀ j, j<m.horizon → Arrival m j (ins j) := grid_input pos (fixed_batches u)
  have endAt : (n+1)*q ≤ m.horizon := Nat.mul_le_mul_right q inside
  rw [Nat.succ_mul] at endAt
  obtain ⟨l,state⟩ := reached (n:=n*q) (w:=w) (Stable.start m) (fun _ => rfl) arr
    (by rw [Nat.zero_add]; omega)
  rw [Nat.zero_add] at state
  have first := single state (arr _ (by omega)) (by omega) (fun _ _ => rfl)
  have key : ins (n*q)=Raw.get xs n := by simp [ins,expand,Nat.mul_div_cancel _ pos]
  rw [key] at first
  have blank : ∀ j, n*q+1 ≤ j → j<n*q+1+(q-1) → ins j=[] := by
    intro j low high
    apply expanded_silent
    have eq : j = n*q+(j-n*q) := by omega
    conv => lhs; rw [eq]
    rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Cursor.point
  rw [Nat.succ_mul,Cursor.finish_add,Nat.zero_add]
  conv => rhs; arg 1; arg 5; rw [show q=q-1+1 by omega]
  unfold ins at key
  rw [Cursor.finish,key]
  exact blanks first.1 (fun _ => rfl) arr (by omega) blank first.2

theorem suffix (pos : 0<q) (u : valid xs) (n : Nat) :
    Whole.Runs (Cursor.point xs w q n).frame (xs.drop n) ((online xs w q).drop n) := by
  have len : (online xs w q).length=xs.length := Path.sample_length _ _ _ _
  suffices ∀ rem, xs.drop n=rem →
      Whole.Runs (Cursor.point xs w q n).frame rem ((online xs w q).drop n) from this _ rfl
  intro rem
  induction rem generalizing n with
  | nil =>
    intro eq
    have endAt := congrArg List.length eq
    rw [List.length_drop,List.length_nil] at endAt
    rw [List.drop_eq_nil_of_le (show (online xs w q).length ≤ n by omega)]
    exact .nil _
  | cons b bs ih =>
    intro eq
    have size := congrArg List.length eq
    rw [List.length_drop,List.length_cons] at size
    have early : n<xs.length := by omega
    have step := interval (w:=w) pos u early
    have right : n<(online xs w q).length := by omega
    rw [List.drop_eq_getElem_cons early] at eq
    obtain ⟨head,tail⟩ := List.cons.inj eq
    rw [List.drop_eq_getElem_cons right,← Path.view_get right,← Cursor.point_view pos early]
    rw [Raw.get,List.getElem?_eq_getElem early,head] at step
    exact .cons step (ih (n+1) tail)

theorem intact (pos : 0<q) (u : valid xs) (w : Nat → Nat) :
    Whole.Certified xs (online xs w q) := by
  have z := suffix (w:=w) pos u 0
  rw [List.drop_zero,List.drop_zero,Cursor.point,Nat.zero_mul] at z
  exact Whole.certify u z

theorem stream (u : valid xs) (w : Cursor.Prices) :
    Whole.Certified xs (Runs.stream xs w) := by
  rw [Runs.stream_map,Cursor.stream_eq (Cursor.denom_pos _ _) u (Cursor.denom_ok _ _)]
  exact intact (Cursor.denom_pos _ _) u _

#print axioms suffix
#print axioms intact
#print axioms stream

#print axioms inherited
#print axioms single
#print axioms interval
end Ticket.Threshold.IntactScan
