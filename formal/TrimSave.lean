import TrimReserve

namespace Ticket.Threshold.Changing
open Machine Machine.Raw

variable {m : Model} {f : Nat → Nat} {h : Log} {t n a b q : Nat} {ps : List Pool}
  {ins : Nat → IDs}

def floor_model (m : Model) (f : Nat → Nat) : Model :=
  ⟨m.horizon,m.born,fun _ => f,by intro _ _ _ _ _ _; exact Nat.le_refl _⟩

theorem save_run (w : Window m a b) (low : Floor m f)
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (pos : Positive m) (silent : Silent q ins)
    (st : t<m.horizon → Inv m t h (cut (m.price t) ps)) (valid : Group m h)
    (solo : t<b → Solo (cut (m.price t) ps)) (stop : t+n=m.horizon) :
    let cs := drive m.price ins t ps n
    let funds := bank m f b t (cut (m.price t) ps)
    let payment := Path.totalFrom m 1 t (output (fs ps)) cs +
      placed (floor_model m f) ins t n + Saving.reserve a b t + total f (ids (fs ps))
    let assets := funds + placed m ins t n
    Path.Complete m 1 t cs ∧ Contracts q t (output (fs ps)) cs ∧
    ∃ zs, Group m zs ∧
      payment + 3*h.length ≤ assets + 3*zs.length + rent t (fs ps) ∧
      payment + 2*h.length ≤ assets + 2*zs.length + Path.reads cs := by
  induction n generalizing t ps h with
  | zero =>
    have ends := w.inside
    refine ⟨True.intro,True.intro,_,valid,?_⟩
    have no : ¬t<m.horizon := by omega
    simp only [drive,Path.totalFrom,placed,Saving.reserve,Path.reads,List.map_nil,List.sum_nil,
      bank,liquid,if_neg no,ids_cut]
    omega
  | succ n ih =>
    have early : t<m.horizon := by omega
    let z := execute (m.price t) t (ins t) (cut (m.price t) ps)
    have step : Result m t h (cut (m.price t) ps) (ins t) z :=
      change (st early) (arrival t early) early pos
    have estimates : tight m f a b t (cut (m.price t) ps) (ins t) z :=
      tight_step w low (st early) (arrival t early) early pos solo
    obtain ⟨next,full,write⟩ := estimates
    obtain ⟨ok,down,zs,issued,whole,material⟩ :=
      ih step.next (step.issued.append valid) next (by omega)
    have act : Action m h t (ins t) (cut (m.price t) ps) z :=
      (after_action (st early) (arrival t early) early pos).1
    have floorEq := total_perm f act.inventory
    rw [total_join,ids_cut] at floorEq
    rw [List.length_append] at whole material
    simp only [output_cut,rent_cut] at full write
    dsimp only
    rw [drive,Path.Complete,Contracts,Path.totalFrom,placed,placed]
    refine ⟨⟨step.legal,ok⟩,⟨?_,down⟩,zs,issued,?_⟩
    · intro off
      simpa only [output_cut] using step.silence (silent t off)
    · simp only [floor_model,Path.reads,List.map_cons,List.sum_cons] at material whole ⊢
      have len : (output (fs z.pools)).length=(fs z.pools).length := List.length_map _
      unfold z at *
      omega

#print axioms save_run
end Ticket.Threshold.Changing
