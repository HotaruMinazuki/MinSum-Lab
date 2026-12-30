import Run
import RawInput

/-!
The user-facing statement. An input is a list of lists of arbitrary natural
version identifiers. The sets inserted in different steps are disjoint.
p.price gives the integer *numerators*. A unit of reading is q numerator
units, so the results also cover nonnegative multiples of 1/q.
-/
namespace Ticket.Machine.Raw

def score (p : Path.Input) (q : Nat) (cs : List Path.Frame) :=
  Path.build p cs + Path.reads cs*q

def schedule (p : Path.Input) (ins : List IDs) (q : Nat) (pos : 0 < q) :=
  online p (get ins) q pos

/-- Competitiveness means actual output validity and the inequality against
every sequence of arbitrary overlapping covers, with no additive constant. -/
def Competitive (ins : List IDs) (p : Path.Input) (q : Nat) (cs : List Path.Frame) :=
  Covers ins cs ∧ ∀ cmp, Covers ins cmp → score p q cs ≤ 5*score p q cmp

theorem five_decreasing (ins : List IDs) (price : Nat → Nat → Nat)
    (fall : Falling ins price) (q : Nat) (pos : 0 < q) (unique : valid ins) :
    Competitive ins (dynamic ins price fall) q
      (schedule (dynamic ins price fall) ins q pos) := by
  obtain ⟨ok,bound⟩ := five_grid pos (dynamic_batches (fall:=fall) unique)
  exact ⟨dynamic_original.mp ok,fun cmp hc => bound cmp (dynamic_original.mpr hc)⟩

theorem five_fixed (ins : List IDs) (weight : Nat → Nat)
    (q : Nat) (pos : 0 < q) (unique : valid ins) :
    Competitive ins (fixed ins weight) q (schedule (fixed ins weight) ins q pos) := by
  obtain ⟨ok,bound⟩ := five_grid pos (fixed_batches (weight:=weight) unique)
  exact ⟨fixed_original.mp ok,fun cmp hc => bound cmp (fixed_original.mpr hc)⟩

/-- A check with a real overlap, a change of list ordering, zero records,
empty input steps and a positive non-integer price. -/
def exampleInput : List IDs := [[7,10],[],[12],[],[15],[],[],[]]
def exampleWeight (x : Nat) := if x = 10 then 0 else if x = 12 then 5 else 17
def examplePrice := fixed exampleInput exampleWeight
def exampleOnline := schedule examplePrice exampleInput 3 (by decide)
def exampleCmp : List Path.Frame :=
  [[[7,10]], [[10,7]], [[7,10],[7,12]], [[10,7],[12,7]],
   [[10,7],[12,7],[15]], [[7,10,12,15]], [[7,10,12,15]], [[7,10,12,15]]]

example : Competitive exampleInput examplePrice 3 exampleOnline :=
  five_fixed exampleInput exampleWeight 3 (by decide) (by unfold valid; decide)

-- These two evaluations are diagnostics, separate from both theorems.
#eval exampleOnline
#eval (score examplePrice 3 exampleOnline, score examplePrice 3 exampleCmp)

#print axioms Ticket.Machine.Raw.five_decreasing
#print axioms Ticket.Machine.Raw.five_fixed
end Ticket.Machine.Raw
