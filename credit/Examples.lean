import Snapshot
import Issue

namespace Ticket.Path.Examples

def p : Input := Input.fixed 5
  (fun x => if x < 2 then 0 else if x = 2 then 1 else 5)
  (fun x => if x = 0 then 3 else if x = 1 then 2 else 7)

def fs : List Frame :=
  [ [[0,1],[1]], [[1],[1,0],[2],[0,2]], [[0,1],[2]], [[2,1,0]], [[2],[1,0]] ]

theorem valid : Original p fs := by
  rw [original_iff]
  refine ⟨rfl,?_⟩
  intro j hj
  change j < 5 at hj
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
    <;> simp only [fs,List.getElem_cons_zero,List.getElem_cons_succ]
    <;> refine ⟨by unfold Unique; decide,by decide,?_⟩
    <;> intro x
    <;> by_cases a : x < 2
    <;> by_cases b : x = 2
    <;> simp [p,Input.fixed,a,b] <;> omega

example : build p fs = 48 ∧ reads fs = 11 ∧ (columns 1 fs).length = 7 := by decide

theorem overlap_unscaled :
    Cover (p.grid 1 (by decide)) (columns 1 fs) ∧
    cost (p.grid 1 (by decide)) (columns 1 fs) = 59 := by
  obtain ⟨cv,paid⟩ := unit_bridge valid
  exact ⟨cv,paid.trans (by decide)⟩

theorem overlap_scaled :
    cost ((p.scaled 3).grid 3 (by decide)) (columns 3 fs) = 177 :=
  (scaled_bridge (q:=3) (by decide) valid).2.trans (by decide)

#eval (columns 3 fs).map fun c => (c.lo,c.hi,c.versions)

def p2 : Input := Input.fixed 2 (fun x => x) (fun x => if x=0 then 3 else 2)
def ticks : List Frame := [ [[0]], [[0]], [[0]], [[0],[1]], [[1,0]], [[0,1]] ]
def endFrames := sample 3 p2.steps ticks

theorem sample_counts :
    tickBuild (p2.grid 3 (by decide)) ticks = 10 ∧ reads ticks = 7 ∧
    build p2 endFrames = 8 ∧ reads endFrames * 3 = 6 := by decide

#eval endFrames
#eval (tickBuild (p2.grid 3 (by decide)) ticks, reads ticks,
       build p2 endFrames, reads endFrames * 3)

#print axioms Ticket.Path.Examples.valid
#print axioms Ticket.Path.Examples.overlap_scaled
#print axioms Ticket.Path.Examples.sample_counts
end Ticket.Path.Examples

