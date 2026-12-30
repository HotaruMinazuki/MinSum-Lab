import TrimStep

/-! Generating the output needs the current price row only. The look at
the next row in Result.next is a lemma about the next invocation. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def drive (w : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat) (ps : List Pool) :
    Nat → List Path.Frame
  | 0 => []
  | n+1 =>
    let z := execute (w t) t (ins t) (cut (w t) ps)
    output (fs z.pools) :: drive w ins (t+1) z.pools n

@[simp] theorem drive_length (w : Nat → Nat → Nat) (ins : Nat → IDs) (t : Nat)
    (ps : List Pool) (n : Nat) : (drive w ins t ps n).length = n := by
  induction n generalizing t ps with
  | zero => rfl
  | succ n ih => simp [drive,ih]

def placed (m : Model) (ins : Nat → IDs) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total (m.price t) (ins t) + placed m ins (t+1) n

theorem run_bill {m : Model} {q t n : Nat} {ins : Nat → IDs}
    {ps : List Pool} {h : Log}
    (arrival : ∀ j, j<m.horizon → Arrival m j (ins j))
    (pos : Positive m) (silent : Silent q ins)
    (st : t<m.horizon → Inv m t h (cut (m.price t) ps)) (valid : Group m h)
    (stop : t+n ≤ m.horizon) :
    let cs := drive m.price ins t ps n
    Path.Complete m 1 t cs ∧ Contracts q t (output (fs ps)) cs ∧
    ∃ zs, Group m zs ∧ placed m ins t n + h.length ≤ zs.length ∧
      Path.totalFrom m 1 t (output (fs ps)) cs + 3*h.length ≤
        funds m t (cut (m.price t) ps) + 3*zs.length + placed m ins t n := by
  induction n generalizing t ps h with
  | zero =>
    exact ⟨True.intro,True.intro,_,valid,by simp [placed],by simp [drive,Path.totalFrom,placed]⟩
  | succ n ih =>
    have early : t<m.horizon := by omega
    let z := execute (m.price t) t (ins t) (cut (m.price t) ps)
    have step : Result m t h (cut (m.price t) ps) (ins t) z :=
      change (st early) (arrival t early) early pos
    obtain ⟨ok,down,zs,issued,initial,pay⟩ := ih step.next (step.issued.append valid) (by omega)
    rw [List.length_append] at initial pay
    have head := step.bill
    rw [output_cut] at head
    have fresh := step.initial
    change Path.Complete m 1 t (output (fs z.pools) :: drive m.price ins (t+1) z.pools n) ∧
      Contracts q t (output (fs ps)) (output (fs z.pools) :: drive m.price ins (t+1) z.pools n) ∧
      ∃ zs, Group m zs ∧ placed m ins t (n+1) + h.length ≤ zs.length ∧
      Path.totalFrom m 1 t (output (fs ps))
        (output (fs z.pools) :: drive m.price ins (t+1) z.pools n) + 3*h.length ≤
        funds m t (cut (m.price t) ps) + 3*zs.length + placed m ins t (n+1)
    rw [Path.Complete,Contracts,Path.totalFrom,placed]
    refine ⟨⟨step.legal,ok⟩,⟨?_,down⟩,zs,issued,by omega,by omega⟩
    intro off
    simpa only [output_cut] using step.silence (silent t off)

def online (xs : List IDs) (w : Nat → Nat → Nat) (q : Nat) :=
  Path.sample q xs.length
    (drive (fun j => w (j/q)) (expand q (Raw.get xs)) 0 [] (xs.length*q))

def Active (xs : List IDs) (w : Nat → Nat → Nat) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i, 0 < w i x

theorem grid_four {p : Path.Input} {q : Nat} {ins : Nat → IDs}
    (pos : 0<q) (input : Batches p ins) (paid : Positive (p.grid q pos)) :
    let cs := drive (p.grid q pos).price (expand q ins) 0 [] (p.steps*q)
    let out := Path.sample q p.steps cs
    Path.Original p out ∧ ∀ cmp, Path.Original p cmp →
      score p q out ≤ 3 * score p q cmp +
        placed (p.grid q pos) (expand q ins) 0 (p.steps*q) ∧
      placed (p.grid q pos) (expand q ins) 0 (p.steps*q) ≤ score p q cmp := by
  let m := p.grid q pos
  let cs := drive m.price (expand q ins) 0 [] (p.steps*q)
  obtain ⟨complete,down,log,usable,births,ledger⟩ :=
    run_bill (n:=p.steps*q) (ps:=[]) (h:=[]) (grid_input pos input)
      paid (expanded_silent q _) (fun _ => Inv.start m) (by simp [Group]) (by simp [Path.Input.grid])
  have legal : Path.Legal m 1 cs := ⟨by decide,by simp [cs,m,Path.Input.grid],complete⟩
  have contracts := contracts_intra down
  obtain ⟨good,_,_⟩ := Path.sample_bound legal contracts
  refine ⟨good,?_⟩
  intro cmp covers
  obtain ⟨cover,eq⟩ := Path.grid_bridge pos covers
  have lower := group_bound usable cover
  have invoice := Path.sample_total legal contracts
  have empty : funds m 0 [] = 0 := by simp [funds,phi,reserve]
  change Path.total m 1 cs + 3*0 ≤ funds m 0 [] + 3*log.length + _ at ledger
  rw [eq] at lower
  change score p q (Path.sample q p.steps cs) ≤ 3 * score p q cmp + _ ∧ _
  unfold score
  rw [empty] at ledger
  unfold m at ledger
  omega

theorem four {xs : List IDs} {w : Nat → Nat → Nat} {q : Nat}
    (nz : 0<q) (uniq : valid xs) (pos : Active xs w) (fall : Falling xs w) :
    Raw.Covers xs (online xs w q) ∧ ∀ cmp, Raw.Covers xs cmp →
      score (dynamic xs w fall) q (online xs w q) ≤ 4 * score (dynamic xs w fall) q cmp := by
  have paid : Positive ((dynamic xs w fall).grid q nz) := by
    intro i hi x hx
    have before : i/q < xs.length := (Nat.div_lt_iff_lt_mul nz).mpr hi
    exact pos _ before _ ((in_universe before).mpr ((Nat.le_div_iff_mul_le nz).mpr hx))
  obtain ⟨ok,all⟩ := grid_four nz (dynamic_batches uniq) paid
  refine ⟨dynamic_original.mp ok,?_⟩
  intro cmp covers
  obtain ⟨a,b⟩ := all cmp (dynamic_original.mpr covers)
  exact Nat.le_trans a (by omega)

#print axioms run_bill
#print axioms grid_four
#print axioms four
end Ticket.Threshold.Changing
