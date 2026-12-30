import TSTick
import Theorem

/-! Deterministic fixed-price controller. The only validity requirement
    beyond disjoint batches is a positive total on each nonempty batch.
    No positivity per identifier is required. -/
namespace Ticket.Threshold
open Machine Machine.Raw

def play (w : Nat → Nat) (ins : Nat → IDs) (t : Nat) (ps : List Pool) :
    Nat → List Path.Frame
  | 0 => []
  | n+1 =>
    let z := execute w t (ins t) ps
    output (fs z.pools) :: play w ins (t+1) z.pools n

@[simp] theorem play_length (w : Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (ps : List Pool) (n : Nat) : (play w ins t ps n).length = n := by
  induction n generalizing t ps with
  | zero => rfl
  | succ n ih => simp [play,ih]

theorem play_stream {w : Nat → Nat} {ins : Nat → IDs} {q t n : Nat} {m : Model}
    {ps : List Pool} {h : Log}
    (fixed : ∀ j, m.price j=w)
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (pos : ∀ j, j<m.horizon → ins j ≠ [] → 0<total w (ins j))
    (silent : Silent q ins)
    (st : Inv m t h ps) (stop : t+n ≤ m.horizon) :
    Stream m q t (output (fs ps)) (phi t ps) h (play w ins t ps n) := by
  induction n generalizing t ps h with
  | zero => exact Stream.nil _ _ _ _
  | succ n ih =>
    have early : t<m.horizon := by omega
    have step := transition st (arrival t early) early
      (fun i j => (fixed i).trans (fixed j).symm)
      (by rw [fixed]; exact pos t early)
    rw [fixed t] at step
    rw [play]
    exact Stream.cons step.next.frame (fun off => step.silence (silent _ off))
      step.issued step.bill (ih step.next (by omega))

def positive (xs : List IDs) (w : Nat → Nat) :=
  ∀ b ∈ xs, b ≠ [] → 0<total w b

def controller (xs : List IDs) (w : Nat → Nat) (q : Nat) :=
  Path.sample q xs.length (play w (expand q (Raw.get xs)) 0 [] (xs.length*q))

def Three (xs : List IDs) (w : Nat → Nat) (q : Nat) (cs : List Path.Frame) :=
  Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
    score (fixed xs w) q cs ≤ 3 * score (fixed xs w) q cmp

theorem expand_positive {xs : List IDs} {w : Nat → Nat} {q t : Nat}
    (pos : positive xs w) (nz : 0<q) (stop : t<xs.length*q)
    (ne : expand q (Raw.get xs) t ≠ []) : 0<total w (expand q (Raw.get xs) t) := by
  have idx : t/q<xs.length := (Nat.div_lt_iff_lt_mul nz).mpr stop
  apply pos _ _ ne
  by_cases eq : t%q=0
  · simp only [expand,eq,if_true,Raw.get,List.getElem?_eq_getElem idx,Option.getD_some]
    exact List.getElem_mem _
  · exact False.elim (ne (if_neg eq))

theorem three_positive (xs : List IDs) (w : Nat → Nat) (q : Nat)
    (nz : 0<q) (uniq : valid xs) (pos : positive xs w) :
    Three xs w q (controller xs w q) := by
  let m := (fixed xs w).grid q nz
  have tr : Stream m q 0 [] 0 [] (play w (expand q (Raw.get xs)) 0 [] (xs.length*q)) :=
    play_stream (m:=m) (fun _ => rfl) (grid_input nz (fixed_batches uniq))
      (fun _ stop => expand_positive pos nz stop) (expanded_silent q _)
      (Inv.start m) (by simp [m,fixed,Path.Input.grid,Path.Input.fixed])
  obtain ⟨ok,bound⟩ := grid_three nz tr (play_length _ _ _ _ _)
  exact ⟨fixed_original.mp ok,fun cmp good => bound cmp (fixed_original.mpr good)⟩

example : Three exampleInput exampleWeight 3 (controller exampleInput exampleWeight 3) :=
  three_positive _ _ _ (by decide) (by unfold valid exampleInput; decide)
    (by simp [positive,exampleInput,exampleWeight,total])

#eval controller exampleInput exampleWeight 3
#eval (score examplePrice 3 (controller exampleInput exampleWeight 3),
       score examplePrice 3 exampleCmp)

#print axioms play_stream
#print axioms three_positive
end Ticket.Threshold
