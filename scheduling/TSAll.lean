import TSSettle

/-! End-to-end deterministic 3-competitiveness on *all* fixed grids.
    The controller uses no infinite selection and has no weight floor. -/
namespace Ticket.Threshold
open Machine Machine.Raw

def start : Store := ⟨[],[]⟩

def replay (w : Nat → Nat) (ins : Nat → IDs) (t : Nat) (s : Store) :
    Nat → List Path.Frame
  | 0 => []
  | n+1 =>
    let r := advance w t (ins t) s
    r.store.frame :: replay w ins (t+1) r.store n

def online (xs : List IDs) (w : Nat → Nat) (q : Nat) :=
  Path.sample q xs.length (replay w (expand q (Raw.get xs)) 0 start (xs.length*q))

@[simp] theorem replay_length (w : Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (s : Store) (n : Nat) : (replay w ins t s n).length = n := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih => simp [replay,ih]

theorem replay_stream {w : Nat → Nat} {ins : Nat → IDs} {q t n : Nat} {m : Model}
    {s : Store} {h : Log}
    (fixed : ∀ j, m.price j=w)
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (silent : Silent q ins)
    (st : Stable m t h s) (stop : t+n ≤ m.horizon) :
    Stream m q t s.frame (s.bank t) h (replay w ins t s n) := by
  induction n generalizing t s h with
  | zero => exact Stream.nil _ _ _ _
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := advance_ok st (arrival t early) early
      (fun i j => (fixed i).trans (fixed j).symm)
    rw [fixed t] at step
    rw [replay]
    exact Stream.cons step.state.frame (fun off => step.quiet (silent _ off))
      step.issued step.cost (ih step.state (by omega))

theorem three (xs : List IDs) (w : Nat → Nat) (q : Nat)
    (nz : 0<q) (uniq : valid xs) : Three xs w q (online xs w q) := by
  let m := (fixed xs w).grid q nz
  have tr : Stream m q 0 [] 0 [] (replay w (expand q (Raw.get xs)) 0 start (xs.length*q)) :=
    replay_stream (m:=m) (fun _ => rfl) (grid_input nz (fixed_batches uniq))
      (expanded_silent q _) (Stable.start m)
      (by simp [m,fixed,Path.Input.grid,Path.Input.fixed])
  obtain ⟨ok,bound⟩ := grid_three nz tr (replay_length _ _ _ _ _)
  exact ⟨fixed_original.mp ok,fun cmp good => bound cmp (fixed_original.mpr good)⟩

variable {w v : Nat → Nat} {xs ys : List IDs} {t n q : Nat}

theorem same_advance {b : IDs} (seen : ∀ x ∈ b, w x=v x) (t : Nat) (s : Store) :
    advance w t b s=advance v t b s := by
  have eq : total w b=total v b :=
    Nat.le_antisymm (total_mono (fun x hx => Nat.le_of_eq (seen x hx)))
      (total_mono (fun x hx => Nat.le_of_eq (seen x hx).symm))
  simp only [advance,deferred,entering,eq]
  split
  · rw [same_step (w:=w) (v:=v) (b:=[]) (by simp)]
  · rw [same_step seen]

theorem same_replay {ins other : Nat → IDs} {a b : Nat}
    (seen : ∀ j, t ≤ j → j < t+n → ins j = other j ∧ ∀ x ∈ ins j, w x=v x)
    (left : n ≤ a) (right : n ≤ b) (s : Store) :
    (replay w ins t s a).take n = (replay v other t s b).take n := by
  induction n generalizing a b t s with
  | zero => simp
  | succ n ih =>
    obtain ⟨same,eq⟩ := seen t (Nat.le_refl _) (by omega)
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [replay,replay,List.take_succ_cons,List.take_succ_cons,← same,same_advance eq]
        exact congrArg (List.cons _) (ih (fun j lo hi => seen j (by omega) (by omega))
          (by omega) (by omega) _)

theorem online_causal (pos : 0<q) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (seen : ∀ x ∈ (xs.take n).flatten, w x=v x) :
    (online xs w q).take n = (online ys v q).take n := by
  apply sample_take pos lh rh
  apply same_replay _ (Nat.mul_le_mul_right q lh) (Nat.mul_le_mul_right q rh)
  intro j _ hi
  have idx := (Nat.div_lt_iff_lt_mul pos).mpr (show j<n*q by omega)
  refine ⟨by simp only [expand,get_prefix same _ idx],?_⟩
  intro x hx
  apply seen
  have eq : Raw.get (xs.take n) (j/q)=Raw.get xs (j/q) := by
    simp [Raw.get,List.getElem?_take,idx]
  apply get_mem (i:=j/q)
  rw [eq]
  unfold expand at hx
  split at hx
  · exact hx
  · contradiction

def demo : List IDs := [[10],[],[7],[9],[],[12],[],[15],[],[16],[],[]]
def amounts (x : Nat) := if x=7 then 8 else if x=12 then 5 else if x=15 then 17 else 0

example : Three demo amounts 3 (online demo amounts 3) :=
  three _ _ _ (by decide) (by unfold valid demo; decide)

#eval online demo amounts 3
#eval score (fixed demo amounts) 3 (online demo amounts 3)

#print axioms replay_stream
#print axioms three
#print axioms online_causal
end Ticket.Threshold
