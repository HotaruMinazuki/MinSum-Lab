import TSSeal

namespace Ticket.Threshold
open Machine

def host (prev : Path.Frame) (t budget : Nat) (z : Out) : Option Box :=
  match (fs z.pools).find? (fun f => !decide (Path.Seen f.ids prev)) with
  | some k => some k
  | none => (fs z.pools).find? (fun f =>
      decide (f.jobs.length + phi t z.pools ≤ budget + 3*z.marks.length))

def affix (prev : Path.Frame) (t budget : Nat) (z : Out) (zs : IDs) :=
  if zs=[] then z.pools else
    match host prev t budget z with
    | some f => sealing f zs z.pools
    | none => z.pools

variable {m : Model} {h : Log} {t budget : Nat} {prev : Path.Frame}
  {z : Out} {ps : List Pool} {xs zs : IDs}

theorem Action.actual_bill (ok : Action m h t xs ps z)
    (old : output (fs ps) ⊆ prev) :
    bill (m.price t) prev (fs z.pools) + phi t z.pools ≤
      phi t ps + 3*z.marks.length := by
  have recd := ok.funds (newFee (m.price t) prev) (by
    intro k
    unfold newFee
    split <;> omega)
  have zero : fee (newFee (m.price t) prev) (fs ps)=0 := by
    apply Path.sum_zero
    intro f hf
    have seen : Path.Seen f.ids prev :=
      ⟨f.ids,old (List.mem_map.mpr ⟨f,hf,rfl⟩),Path.Same.refl _⟩
    simp [newFee,seen]
  rw [zero,Nat.zero_add] at recd
  exact recd

theorem host_ok (paid : Funded t budget z) (fit : OK m h t z.pools)
    (account : bill (m.price t) prev (fs z.pools)+phi t z.pools ≤ budget+3*z.marks.length) :
    ∃ f ∈ fs z.pools, host prev t budget z=some f ∧
      bill (m.price t) prev (fs z.pools)+total (m.price t) f.ids+phi t z.pools ≤
        budget+3*z.marks.length + newFee (m.price t) prev f.ids := by
  rw [host]
  cases eq : (fs z.pools).find? (fun f => !decide (Path.Seen f.ids prev)) with
  | some f =>
    have no : ¬Path.Seen f.ids prev := by simpa using List.find?_some eq
    refine ⟨f,List.mem_of_find?_eq_some eq,rfl,?_⟩
    rw [newFee,if_neg no]
    omega
  | none =>
    have zero : bill (m.price t) prev (fs z.pools)=0 := by
      apply Path.sum_zero
      intro f hf
      have earlier : Path.Seen f.ids prev := by
        simpa using (List.find?_eq_none.mp eq) f hf
      simp [newFee,earlier]
    dsimp only
    cases cp : (fs z.pools).find? (fun f =>
        decide (f.jobs.length + phi t z.pools ≤ budget + 3*z.marks.length)) with
    | none =>
      obtain ⟨f,hf,bill⟩ := paid
      exact False.elim ((List.find?_eq_none.mp cp) f hf (decide_eq_true bill))
    | some f =>
      have hf := List.mem_of_find?_eq_some cp
      have localCost : f.jobs.length + phi t z.pools ≤ budget + 3*z.marks.length := by
        simpa using List.find?_some cp
      obtain ⟨_,_,_,ok⟩ := fit.boxes _ hf
      refine ⟨f,hf,rfl,?_⟩
      rw [zero,ok.pure.tally]
      omega

structure Affixed (m : Model) (h : Log) (t budget : Nat) (prev : Path.Frame)
    (z : Out) (zs : IDs) (rs : List Pool) : Prop where
  fit : OK m h t rs
  after : After t rs
  count : (fs rs).length=(fs z.pools).length
  inventory : (ids (fs rs)).Perm (zs++ids (fs z.pools))
  funds : bill (m.price t) prev (fs rs) + phi t rs ≤ budget+3*z.marks.length

theorem affix_ok (paid : Funded t budget z)
    (fit : OK m h t z.pools) (after : After t z.pools)
    (nd : (ids (fs z.pools)).Nodup) (free : total (m.price t) zs=0)
    (account : bill (m.price t) prev (fs z.pools)+phi t z.pools ≤ budget+3*z.marks.length) :
    Affixed m h t budget prev z zs (affix prev t budget z zs) := by
  unfold affix
  split
  · rename_i void
    exact ⟨fit,after,rfl,by simp [void],account⟩
  · obtain ⟨f,hf,chosen,invoice⟩ := host_ok paid fit account
    obtain ⟨_,_,_,ok⟩ := fit.boxes _ hf
    obtain ⟨inv,fee⟩ := seal_change ok.not_empty nd hf prev (m.price t) free
    rw [chosen]
    refine ⟨fit.sealed free f,after.sealed zs f,?_,?_,?_⟩
    · simp
    · simpa only [fs_sealing] using inv
    · simp only [fs_sealing,phi_sealing]
      omega

#print axioms host_ok
#print axioms affix_ok
end Ticket.Threshold
