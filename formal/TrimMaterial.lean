import TrimWrite

namespace Ticket.Threshold.Changing
open Machine Machine.Raw

theorem run_material {m : Model} {q t n : Nat} {ins : Nat → IDs}
    {ps : List Pool} {h : Log}
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (pos : Positive m) (silent : Silent q ins)
    (st : t<m.horizon → Inv m t h (cut (m.price t) ps)) (valid : Group m h)
    (stop : t+n ≤ m.horizon) :
    let cs := drive m.price ins t ps n
    Path.Complete m 1 t cs ∧ Contracts q t (output (fs ps)) cs ∧
    ∃ zs, Group m zs ∧ placed m ins t n + h.length ≤ zs.length ∧
      Path.totalFrom m 1 t (output (fs ps)) cs + 2*h.length ≤
        credit m t (cut (m.price t) ps) + 2*zs.length + placed m ins t n + Path.reads cs := by
  induction n generalizing t ps h with
  | zero =>
    exact ⟨True.intro,True.intro,_,valid,by simp [placed],by simp [drive,Path.totalFrom,placed,Path.reads]⟩
  | succ n ih =>
    have early : t<m.horizon := by omega
    let z := execute (m.price t) t (ins t) (cut (m.price t) ps)
    have step : Result m t h (cut (m.price t) ps) (ins t) z :=
      change (st early) (arrival t early) early pos
    obtain ⟨ok,down,zs,issued,initial,pay⟩ := ih step.next (step.issued.append valid) (by omega)
    rw [List.length_append] at initial pay
    have head : Path.charge m 1 t (output (fs (cut (m.price t) ps))) (output (fs z.pools)) +
        credit m (t+1) (cut (m.price (t+1)) z.pools) ≤ credit m t (cut (m.price t) ps) +
        2*z.marks.length + total (m.price t) (ins t) + (output (fs z.pools)).length :=
      write_step (st early) (arrival t early) early pos
    rw [output_cut] at head
    have fresh := step.initial
    change Path.Complete m 1 t (output (fs z.pools) :: drive m.price ins (t+1) z.pools n) ∧
      Contracts q t (output (fs ps)) (output (fs z.pools) :: drive m.price ins (t+1) z.pools n) ∧
      ∃ zs, Group m zs ∧ placed m ins t (n+1) + h.length ≤ zs.length ∧
      Path.totalFrom m 1 t (output (fs ps))
        (output (fs z.pools) :: drive m.price ins (t+1) z.pools n) + 2*h.length ≤
        credit m t (cut (m.price t) ps) + 2*zs.length + placed m ins t (n+1) +
        Path.reads (output (fs z.pools) :: drive m.price ins (t+1) z.pools n)
    rw [Path.Complete,Contracts,Path.totalFrom,placed]
    simp only [Path.reads,List.map_cons,List.sum_cons] at pay ⊢
    refine ⟨⟨step.legal,ok⟩,⟨?_,down⟩,zs,issued,by omega,by omega⟩
    intro off
    simpa only [output_cut] using step.silence (silent t off)

theorem grid_material {p : Path.Input} {q : Nat} {ins : Nat → IDs}
    (pos : 0<q) (input : Batches p ins) (paid : Positive (p.grid q pos)) :
    let cs := drive (p.grid q pos).price (expand q ins) 0 [] (p.steps*q)
    let out := Path.sample q p.steps cs
    Path.Original p out ∧ ∀ cmp, Path.Original p cmp →
      Path.build p out ≤ 2 * score p q cmp +
        placed (p.grid q pos) (expand q ins) 0 (p.steps*q) ∧
      placed (p.grid q pos) (expand q ins) 0 (p.steps*q) ≤ score p q cmp := by
  let m := p.grid q pos
  let cs := drive m.price (expand q ins) 0 [] (p.steps*q)
  obtain ⟨complete,down,log,usable,births,ledger⟩ :=
    run_material (n:=p.steps*q) (ps:=[]) (h:=[]) (grid_input pos input)
      paid (expanded_silent q _) (fun _ => Inv.start m) (by simp [Group]) (by simp [Path.Input.grid])
  have legal : Path.Legal m 1 cs := ⟨by decide,by simp [cs,m,Path.Input.grid],complete⟩
  have contracts := contracts_intra down
  obtain ⟨good,invoice,_⟩ := Path.sample_bound legal contracts
  refine ⟨good,?_⟩
  intro cmp covers
  obtain ⟨cover,eq⟩ := Path.grid_bridge pos covers
  have lower := group_bound usable cover
  have empty : credit m 0 [] = 0 := by simp [credit,reserve]
  change Path.total m 1 cs + 2*0 ≤ credit m 0 [] + 2*log.length + _ + Path.reads cs at ledger
  rw [eq] at lower
  change Path.build p (Path.sample q p.steps cs) ≤ 2 * score p q cmp + _ ∧ _
  unfold score
  rw [empty,Path.total_ticks] at ledger
  unfold m at ledger
  omega


#print axioms run_material
#print axioms grid_material
end Ticket.Threshold.Changing
