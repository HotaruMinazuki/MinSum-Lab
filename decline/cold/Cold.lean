import Std

namespace Cold

/- A fixed version has three logical states relative to a fixed successor.
Zero is prior to the first shadow. A first local issue made when already
stale moves to state one. The successor is either still owed (1), or has
already entered the file permanently (2). Neither state admits a stale
positive issue again. The proof that file histories obey this model is the
containment argument in COLD.md, not a Lean assumption about global keys. -/
inductive State where
  | before
  | owed
  | joined

inductive Step : State → Bool → State → Prop
  | quiet (s : State) : Step s false s
  | join (s : State) : Step s false .joined
  | staleOwed : Step .before true .owed
  | staleJoined : Step .before true .joined

inductive Path : State → Nat → State → Prop
  | nil (s : State) : Path s 0 s
  | cons {a b c : State} {n : Nat} {stale : Bool} :
      Step a stale b → Path b n c → Path a (n + (if stale then 1 else 0)) c

def left : State → Nat
  | .before => 1
  | _ => 0

theorem once {a b : State} {n : Nat} (p : Path a n b) : n ≤ left a := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons h _ ih => cases h <;> simp [left] at * <;> omega

theorem release {b w d g m fee : Nat} (hold : b ≤ m) (nom : g = b+w+d)
    (actual : fee ≤ 2*g) : fee ≤ 2*m+2*w+2*d := by omega

theorem account {M W D L B R Z opt init : Nat}
    (mass : M+L=W+D) (build : B ≤ 2*M+2*W+2*D) (read : R ≤ W+Z)
    (cert : 5*W+Z ≤ 5*opt+5*init) (first : init ≤ opt) :
    B+R+2*L ≤ 10*opt+4*D := by omega

/- Calendar coordinates are integers. The hypotheses include the next two
algebraic values of the second insertion price, not extra oracle inputs. -/
structure Calendar where
  s : Int
  a : Int
  b : Int
  q : Int
  r : Int
  v : Int

def h (c : Calendar) := c.b-c.q+3
def next (c : Calendar) : Calendar :=
  ⟨c.s+c.q, c.a+h c, 2*c.b+1, h c-1+c.r, h c, h c-1⟩

def Good (c : Calendar) : Prop :=
  3 ≤ c.r ∧ c.r+2 ≤ c.q ∧ c.q ≤ c.a ∧ c.a ≤ c.b ∧
  2 ≤ c.v ∧ c.v < c.q ∧
  3 ≤ h c ∧ h c ≤ c.a ∧
  3 ≤ h (next c) ∧ h (next c) ≤ (next c).a ∧
  3 ≤ h (next (next c)) ∧ h (next (next c)) ≤ (next (next c)).a

def seed : Calendar := ⟨24,33,38,23,12,11⟩

theorem initial : Good seed := by unfold Good; decide

theorem three_layers (c : Calendar) :
    h (next (next (next c))) = h c + 4*c.b+4 ∧
    (next (next (next c))).a = c.a+4*c.b+7 := by
  simp only [h,next]
  omega

theorem stable (c : Calendar) (ok : Good c) : Good (next c) := by
  have hr := three_layers c
  unfold Good at *
  simp only [next,h] at *
  omega

def level : Nat → Calendar
  | 0 => seed
  | n+1 => next (level n)

theorem all_levels (n : Nat) : Good (level n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact stable _ ih

theorem events (c : Calendar) (ok : Good c) :
    c.s+1 < c.s+c.v ∧
    c.s+c.v < c.s+c.q ∧
    c.s+1 < c.s+c.q-1 ∧
    c.s+c.q < c.s+c.b+2 ∧
    c.s+c.q-1+h c = c.s+c.b+2 ∧
    c.b < c.b+1 ∧ c.b+c.a ≥ c.b+1 ∧
    h c ≤ c.a ∧ (next c).a ≤ (next c).b ∧
    (next c).s + (next c).v = c.s+c.b+2 ∧
    (next c).s + (next c).q = c.s+c.b+2+c.r := by
  simp only [Good,h,next] at *
  repeat' first | constructor | omega

#print axioms once
#print axioms release
#print axioms account
#print axioms three_layers
#print axioms stable
#print axioms all_levels
#print axioms events
end Cold
