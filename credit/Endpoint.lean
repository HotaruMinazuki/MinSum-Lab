import Run
import RawInput

/-! Prefix causality for the actual endpoint sequence.
Only an arriving or already present ID can affect the step's output. -/
namespace Ticket.Machine

private theorem cut_view {xs : List Path.Frame} {n j : Nat} (h : j < n) :
    Path.view (xs.take n) j = Path.view xs j := by
  simp [Path.view,List.getElem?_take,h]

theorem sample_take {q n a b : Nat} {xs ys : List Path.Frame} (pos : 0 < q)
    (ha : n ≤ a) (hb : n ≤ b) (same : xs.take (n*q) = ys.take (n*q)) :
    (Path.sample q a xs).take n = (Path.sample q b ys).take n := by
  have la : ((Path.sample q a xs).take n).length = n := by
    rw [List.length_take, Path.sample, Path.sample_length, Nat.min_eq_left ha]
  have lb : ((Path.sample q b ys).take n).length = n := by
    rw [List.length_take, Path.sample, Path.sample_length, Nat.min_eq_left hb]
  apply List.ext_getElem (la.trans lb.symm)
  intro j hj hk
  have h : j < n := by omega
  have l : (j+1)*q-1 < n*q := by
    have low := Nat.mul_pos (show 0 < j+1 by omega) pos
    have high := Nat.mul_le_mul_right q (show j+1 ≤ n by omega)
    omega
  rw [← Path.view_get hj,← Path.view_get hk,cut_view h,cut_view h,
      Path.sample_endpoint pos (Nat.lt_of_lt_of_le h ha),
      Path.sample_endpoint pos (Nat.lt_of_lt_of_le h hb),
      ← cut_view (xs:=xs) l, ← cut_view (xs:=ys) l, same]

theorem endpoint_causal {p r : Path.Input} {xs ys : Nat → IDs} {q n : Nat}
    (pos : 0 < q) (lh : n ≤ p.steps) (rh : n ≤ r.steps)
    (seen : ∀ i, i < n → p.price i = r.price i ∧ xs i = ys i) :
    (online p xs q pos).take n = (online r ys q pos).take n := by
  apply sample_take pos lh rh
  let a := p.grid q pos
  let b := r.grid q pos
  have same : ∀ j, 0 ≤ j → j < 0+n*q →
      a.price j = b.price j ∧ expand q xs j = expand q ys j := by
    intro j _ hj
    obtain ⟨hp,hx⟩ := seen (j/q) ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
    exact ⟨hp, by simp [expand,hx]⟩
  exact (causal (p:=a.price) (xs:=expand q xs) (r:=a.price) (ys:=expand q xs)
    (t:=0) (fun _ _ _ => ⟨rfl,rfl⟩) (Nat.mul_le_mul_right q lh) []).trans
      (causal same (Nat.mul_le_mul_right q rh) []).symm

theorem read_only_released {a : Harvest} {p r : Nat → Nat}
    (seen : ∀ x ∈ a.out, p x = r x) (t : Nat) :
    a.output p t = a.output r t := by
  have equal : a.weight p = a.weight r :=
    Nat.le_antisymm (total_mono (fun x hx => Nat.le_of_eq (seen x hx)))
      (total_mono (fun x hx => Nat.le_of_eq (seen x hx).symm))
  simp only [Harvest.output,Harvest.root,Harvest.finish,Harvest.limit,equal]

theorem visible_run {m : Model} {r : Nat → Nat → Nat} {xs ys : Nat → IDs}
    (births : ∀ t, t < m.horizon → Arrival m t (xs t))
    {t n : Nat} {bs : List Bank} {s : Clocks} (st : State m s t bs)
    (stop : t+n ≤ m.horizon)
    (seen : ∀ j, t ≤ j → j < t+n → xs j = ys j ∧
        ∀ x, m.born x ≤ j → m.price j x = r j x) :
    run m.price xs t bs n = run r ys t bs n := by
  induction n generalizing t s bs with
  | zero => rfl
  | succ n ih =>
    have inside : t < m.horizon := by omega
    have arr := births t inside
    obtain ⟨same,visible⟩ := seen t (Nat.le_refl _) (by omega)
    have next := (one_tick st arr inside).next
    have agree : execute t (m.price t) (xs t) bs = execute t (r t) (ys t) bs := by
      rw [← same,execute,execute]
      exact read_only_released (fun x hx => visible x ((st.plan arr).available x hx).1) t
    rw [run,run,← agree]
    exact congrArg (List.cons _) (ih next (by omega) (fun j lo hi => seen j (by omega) (by omega)))

theorem endpoint_visible {p r : Path.Input} {xs ys : Nat → IDs} {q n : Nat}
    (pos : 0 < q) (births : Batches p xs) (lh : n ≤ p.steps) (rh : n ≤ r.steps)
    (seen : ∀ i, i < n → xs i = ys i ∧ ∀ x, p.born x ≤ i → p.price i x = r.price i x) :
    (online p xs q pos).take n = (online r ys q pos).take n := by
  apply sample_take pos lh rh
  let a := p.grid q pos
  let b := r.grid q pos
  have same : ∀ j, 0 ≤ j → j < 0+n*q →
      expand q xs j = expand q ys j ∧ ∀ x, a.born x ≤ j → a.price j x = b.price j x := by
    intro j _ hj
    obtain ⟨hx,hp⟩ := seen (j/q) ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
    exact ⟨by simp [expand,hx],fun x h => hp x ((Nat.le_div_iff_mul_le pos).mpr h)⟩
  have long := Nat.mul_le_mul_right q lh
  have le : 0+n*q ≤ a.horizon := by simpa [a,Path.Input.grid] using long
  have v := visible_run (grid_input pos births) (initial a) le same
  exact (causal (p:=a.price) (xs:=expand q xs) (r:=a.price) (ys:=expand q xs)
    (t:=0) (fun _ _ _ => ⟨rfl,rfl⟩) long []).trans (v.trans
      (causal (p:=b.price) (xs:=expand q ys) (r:=b.price) (ys:=expand q ys)
        (t:=0) (fun _ _ _ => ⟨rfl,rfl⟩) (Nat.mul_le_mul_right q rh) []).symm)

namespace Raw

theorem get_prefix {xs ys : List IDs} {n : Nat} (same : xs.take n = ys.take n)
    (i : Nat) (hi : i < n) : get xs i = get ys i := by
  have h := congrArg (fun z => get z i) same
  simpa [get,List.getElem?_take,hi] using h

theorem fixed_endpoint {xs ys : List IDs} {weight : Nat → Nat} {q n : Nat}
    (pos : 0 < q) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) :
    (online (fixed xs weight) (get xs) q pos).take n =
    (online (fixed ys weight) (get ys) q pos).take n :=
  endpoint_causal pos lh rh (fun i hi => ⟨rfl,get_prefix same i hi⟩)

theorem dynamic_endpoint {xs ys : List IDs} {p r : Nat → Nat → Nat}
    {left : Falling xs p} {right : Falling ys r} {q n : Nat}
    (pos : 0 < q) (unique : valid xs) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, p i x = r i x) :
    (online (dynamic xs p left) (get xs) q pos).take n =
    (online (dynamic ys r right) (get ys) q pos).take n :=
  endpoint_visible pos (dynamic_batches unique) lh rh
    (fun i hi => ⟨get_prefix same i hi,fun x hx =>
      seen i hi x ((in_universe (Nat.lt_of_lt_of_le hi lh)).mpr hx)⟩)

end Raw
end Ticket.Machine

#print axioms Ticket.Machine.endpoint_causal
#print axioms Ticket.Machine.visible_run
#print axioms Ticket.Machine.endpoint_visible
#print axioms Ticket.Machine.Raw.fixed_endpoint
#print axioms Ticket.Machine.Raw.dynamic_endpoint

