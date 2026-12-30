import Fractional

/-! Exact bank state at a tick boundary. The endpoint theorem in Scale
tracked frames. Here we also retain hidden controller state so a running
installation can change its resolution without replaying the prefix. -/
namespace Ticket.Machine.Scale

def finish (p : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat) (bs : List Bank) :
    Nat → List Bank
  | 0 => bs
  | n+1 => finish p ins (t+1) (execute t (p t) (ins t) bs) n

theorem finish_add (p : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (bs : List Bank) (n r : Nat) :
    finish p ins t bs (n+r) = finish p ins (t+n) (finish p ins t bs n) r := by
  induction n generalizing t bs with
  | zero => simp [finish]
  | succ n ih =>
    rw [Nat.succ_add,finish,finish,ih,show t+1+n = t+n.succ by omega]

theorem finish_last (p : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (bs : List Bank) {n : Nat} (pos : 0 < n) :
    Path.state (run p ins t bs n) n = cover (finish p ins t bs n) := by
  induction n generalizing t bs with
  | zero => contradiction
  | succ n ih =>
    rw [run,finish]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Path.state,Path.view_succ]
      exact ih _ _ (Nat.succ_pos _)

theorem finish_seen {p r : Nat → Nat → Nat} {xs ys : Nat → IDs} {t n : Nat}
    (seen : ∀ j, t ≤ j → j < t+n → p j = r j ∧ xs j = ys j)
    (bs : List Bank) : finish p xs t bs n = finish r ys t bs n := by
  induction n generalizing t bs with
  | zero => rfl
  | succ n ih =>
    obtain ⟨cost,batch⟩ := seen t (Nat.le_refl _) (by omega)
    rw [finish,finish,← cost,← batch]
    exact ih (fun j lo hi => seen j (by omega) (by omega)) _

theorem finish_visible {m : Model} {r : Nat → Nat → Nat} {xs ys : Nat → IDs}
    (births : ∀ t, t < m.horizon → Arrival m t (xs t))
    {t n : Nat} {bs : List Bank} {s : Clocks} (st : State m s t bs)
    (stop : t+n ≤ m.horizon)
    (seen : ∀ j, t ≤ j → j < t+n → xs j = ys j ∧
        ∀ x, m.born x ≤ j → m.price j x = r j x) :
    finish m.price xs t bs n = finish r ys t bs n := by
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
    rw [finish,finish,← agree]
    exact ih next (by omega) (fun j lo hi => seen j (by omega) (by omega))

theorem quiet_finish {u n : Nat} {bs : List Bank} {p : Nat → Nat → Nat}
    {ins : Nat → IDs} {xs : IDs} (q : Quiet (u+n) bs)
    (quiet : ∀ j, u ≤ j → j < u+n → ins j = [] ∧ total (p j) xs = 0) :
    finish p ins u (archive u xs bs) n = archive (u+n) xs bs := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    obtain ⟨fresh,zero⟩ := quiet u (by omega) (by omega)
    have step := renew q (show u < u+n.succ by omega) zero
    have time : u+n.succ = u+1+n := by omega
    rw [finish,fresh,step,time]
    rw [time] at q
    exact ih q (fun j lo hi => quiet j (by omega) (by omega))

theorem finish_block {k : Nat} (pos : 0 < k) {m : Model} {s : Clocks} {t : Nat}
    {bs : List Bank} {ins : Nat → IDs} (st : State m s t bs)
    (birth : Arrival m t (ins t)) (inside : t < m.horizon) :
    finish (prices k m.price) (expand k ins) (t*k) (bs.map (bank k)) k =
      (advance m t (ins t) bs).map (bank k) := by
  obtain ⟨zs,rest,q,free,first,last⟩ := block_shape pos st birth inside
  let u := t*k+1
  let n := k-1
  have toEnd : u+n = (t+1)*k := by unfold u n; rw [Nat.succ_mul]; omega
  have all : ∀ j, u ≤ j → j < u+n →
      expand k ins j = [] ∧ total (prices k m.price j) zs = 0 := by
    intro j lo hi
    rw [toEnd] at hi
    obtain ⟨quot,rem⟩ := interior pos lo hi
    rw [expand,if_neg rem,prices,quot]
    exact ⟨rfl,free⟩
  have tail := quiet_finish (show Quiet (u+n) rest by rw [toEnd]; exact q) all
  rw [toEnd] at tail
  have price0 : prices k m.price (t*k) = price k (m.price t) := by
    rw [prices,Nat.mul_div_cancel t pos]
  have batch0 : expand k ins (t*k) = ins t := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel t pos]
  have back : k = n+1 := by unfold n; omega
  have use : finish (prices k m.price) (expand k ins) (t*k) (bs.map (bank k)) k =
      finish (prices k m.price) (expand k ins) (t*k) (bs.map (bank k)) (n+1) :=
    congrArg _ back
  rw [use,finish,price0,batch0,first,tail,last]

theorem finish_scale {k : Nat} (pos : 0 < k) {m : Model} {s : Clocks} {t n : Nat}
    {bs : List Bank} {ins : Nat → IDs}
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    (st : State m s t bs) (stop : t+n ≤ m.horizon) :
    finish (prices k m.price) (expand k ins) (t*k) (bs.map (bank k)) (n*k) =
      (finish m.price ins t bs n).map (bank k) := by
  induction n generalizing s t bs with
  | zero => simp [finish]
  | succ n ih =>
    have inside : t < m.horizon := by omega
    have batch := arrival t inside
    have next := (one_tick st batch inside).next
    rw [show (n+1)*k = k+n*k by rw [Nat.succ_mul,Nat.add_comm],finish_add,
        finish_block pos st batch inside,← Nat.succ_mul,ih next (by omega),finish]
    rfl

end Ticket.Machine.Scale

namespace Ticket.Machine.Raw.Fractional
open Scale

def rates (p : Tape) (q t : Nat) := numerator p q (t/q)

def banks (xs : List IDs) (p : Tape) (n q : Nat) :=
  finish (rates p q) (expand q (get xs)) 0 [] (n*q)

theorem cover_banks {xs : List IDs} {p : Tape} {q i : Nat}
    (pos : 0 < q) (inside : i < xs.length) :
    cover (banks xs p (i+1) q) = Path.view (compute xs p q) i := by
  rw [compute,Path.sample_endpoint pos inside]
  let r := rates p q
  let e := expand q (get xs)
  have shorter := Nat.mul_le_mul_right q (show i+1 ≤ xs.length from inside)
  have cut := causal (p:=r) (r:=r) (xs:=e) (ys:=e) (t:=0)
    (fun _ _ _ => ⟨rfl,rfl⟩) shorter []
  have positive := Nat.mul_pos (show 0 < i+1 by omega) pos
  have last := finish_last r e 0 [] positive
  rw [← cut] at last
  have view (f : List Path.Frame) {t : Nat} (h : 0 < t) :
      Path.state f t = Path.view f (t-1) := by
    cases t with
    | zero => contradiction
    | succ t => rfl
  rw [view _ positive] at last
  have less : (i+1)*q-1 < (i+1)*q := by omega
  change cover (finish r e 0 [] ((i+1)*q)) = Path.view (run r e 0 [] (xs.length*q)) _
  rw [← last]
  simp [Path.view,List.getElem?_take,less]

theorem input_take {xs : List IDs} {p : Tape} {n q : Nat} (unique : valid xs)
    (fall : Decreasing xs p) (ok : Compatible (xs.take n) p q) :
    Batches (dynamic (xs.take n) (numerator p q) (fall_units (fall_take fall n) ok)) (get xs) := by
  intro i hi x
  change i < (xs.take n).length at hi
  have low : i < n := by rw [List.length_take] at hi; omega
  have current : get xs i = get (xs.take n) i := by
    simp [get,List.getElem?_take,low]
  rw [current]
  exact arrival_count (valid_take unique n) hi x

theorem banks_scale {xs : List IDs} {p : Tape} {q k n : Nat} (pos : 0 < q)
    (up : 0 < k) (inside : n ≤ xs.length) (unique : valid xs) (fall : Decreasing xs p)
    (ok : Compatible (xs.take n) p q) :
    banks xs p n (q*k) = (banks xs p n q).map (bank k) := by
  let a := dynamic (xs.take n) (numerator p q) (fall_units (fall_take fall n) ok)
  have input : Batches a (get xs) := input_take unique fall ok
  have len : a.steps = n := by
    change (xs.take n).length = n
    rw [List.length_take,Nat.min_eq_left inside]
  let fine := (a.scaled k).grid (q*k) (Nat.mul_pos pos up)
  have horizon : fine.horizon = n*(q*k) := congrArg (fun j => j*(q*k)) len
  have coarse : (a.grid q pos).horizon = n*q := congrArg (fun j => j*q) len
  have exactState := finish_scale up (grid_input pos input) (initial (a.grid q pos))
    (n:=n*q) (by rw [coarse,Nat.zero_add]; exact Nat.le_refl _)
  rw [expand_expand up,prices_grid pos up a,List.map_nil,Nat.zero_mul,
    Nat.mul_assoc] at exactState
  have observed : ∀ j, 0 ≤ j → j < 0+n*(q*k) →
      expand (q*k) (get xs) j = expand (q*k) (get xs) j ∧
      ∀ x, fine.born x ≤ j → fine.price j x = rates p (q*k) j x := by
    intro j _ stop
    refine ⟨rfl,?_⟩
    intro x alive
    have here : j/(q*k) < (xs.take n).length := by
      rw [List.length_take,Nat.min_eq_left inside]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos pos up)).mpr (by omega)
    have born : birth (xs.take n) x ≤ j/(q*k) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos pos up)).mpr alive
    have dvd := ok _ here x ((in_universe here).mpr born)
    have more := Nat.dvd_trans dvd (Nat.dvd_mul_right q k)
    change (p (j/(q*k)) x).units q*k = (p (j/(q*k)) x).units (q*k)
    apply Nat.mul_right_cancel (p (j/(q*k)) x).pos
    rw [Nat.mul_right_comm _ k _,Fee.exact_units dvd,Fee.exact_units more,Nat.mul_assoc]
  have arrivals : Batches (a.scaled k) (get xs) := input
  have visible := finish_visible (grid_input (Nat.mul_pos pos up) arrivals) (initial fine)
    (n:=n*(q*k)) (by rw [Nat.zero_add]; exact Nat.le_of_eq horizon.symm) observed
  exact visible.symm.trans exactState

end Ticket.Machine.Raw.Fractional

#print axioms Ticket.Machine.Scale.finish_scale
#print axioms Ticket.Machine.Raw.Fractional.cover_banks
#print axioms Ticket.Machine.Raw.Fractional.banks_scale

