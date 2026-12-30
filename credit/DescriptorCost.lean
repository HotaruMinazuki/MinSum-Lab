import DescriptorLedger

/-! Exact input and output accounting on an executable action stream. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface Dyadic

theorem fees_from {k : Schema} {xs rem : List IDs} {vs : List Path.Frame}
    {prev : Path.Frame} {i : Nat} {r : List Slot} (ord : Ordered k xs)
    (u : Raw.valid xs) (run : Runs prev rem vs) (rest : xs.drop i = rem)
    (stored : Stored k xs i r) (before : virtual r = prev)
    (labels : prev.flatten.Perm (xs.take i).flatten)
    {old : Retirement.Balance} {entries : Ledger}
    (track : Tracks k (xs.take i).flatten r old entries) (uniform : Retirement.Uniform old)
    {fee charge : Retirement.Tariff} (pay : Prices k xs fee charge) :
    let A := Discard.prune k (xs.take i).flatten (display r)
    let cs := Discard.scan k xs i (projectFrom k xs i r vs)
    let todo := compileFrom k (xs.take i).flatten (table k r) rem vs
    inputFrom charge i entries todo = Retirement.scans (payload k) fee i A old cs ∧
    writesFrom charge i todo = Retirement.writesFrom fee i A cs := by
  induction run generalizing i r old entries with
  | nil => exact ⟨rfl,rfl⟩
  | @cons prev V fresh rem vs merge _ ih =>
    have len := congrArg List.length rest
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at rest
    obtain ⟨head,tail⟩ := List.cons.inj rest
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    rw [row] at merge ⊢
    have current : V.flatten.Perm (arrived xs i) := by
      rw [← Fractional.arrived_step inside]
      exact merge.records.trans ((labels.append_left _).trans List.perm_append_comm)
    have nd := current.nodup_iff.mpr (arrived_nd u i)
    have sub : ∀ H ∈ V, H ⊆ arrived xs i := by
      intro H hH x hx
      exact current.mem_iff.mp (List.mem_flatten.mpr ⟨H,hH,hx⟩)
    have priorND : (virtual r).flatten.Nodup := by
      rw [before]
      apply labels.nodup_iff.mpr
      have present := arrived_nd u i
      rw [← Fractional.arrived_step inside] at present
      exact (List.pairwise_append.mp present).1
    have ready : Ready k xs i r V := by
      refine ⟨ord,u,inside,stored,priorND,?_,nd,merge.files,sub⟩
      intro a ha
      apply merge.old
      rw [← before]
      exact List.mem_map_of_mem ha
    have after := ready.tracks track pay uniform (get xs i)
    obtain ⟨scans,writes⟩ := ih tail (store stored sub) (shadow_eq _ _ _ _) current after
      (Retirement.update_uniform uniform _ _ _ _)
    simp only [compileFrom,Fractional.arrived_step inside,projectFrom,Discard.scan,inputFrom,
      writesFrom,Retirement.scans,Retirement.writesFrom,ready.scanned track,ready.written pay,
      ready.next_table]
    exact ⟨congrArg (_ + ·) scans,congrArg (_ + ·) writes⟩

theorem whole_fees {k : Schema} {xs : List IDs} {vs : List Path.Frame}
    (ord : Ordered k xs) (u : Raw.valid xs) (cert : Certified xs vs)
    {fee charge : Retirement.Tariff} (pay : Prices k xs fee charge) :
    let cs := Discard.collect k xs (project k xs vs)
    let todo := compileFrom k [] [] xs vs
    input charge todo = Retirement.actual (payload k) fee cs ∧
    writes charge todo = Retirement.writesFrom fee 0 [] cs :=
  fees_from (i:=0) (r:=[]) (old:=Retirement.initial) (entries:=[]) ord u cert.steps
    List.drop_zero (by intro a h; contradiction) rfl (List.Perm.refl [])
    (by intro a h; contradiction) (by intro _ _ _; rfl) pay

theorem exact_fees {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) {fee charge : Retirement.Tariff}
    (aligned : Prices k xs fee charge) :
    input charge (run k xs obs) = Retirement.actual (payload k) fee (Latest.output k xs obs) ∧
    writes charge (run k xs obs) = Retirement.writesFrom fee 0 [] (Latest.output k xs obs) := by
  obtain ⟨cert,eq⟩ := Shadow.certified u k obs
  rw [run_eq,Latest.output,eq]
  exact whole_fees ord u cert aligned

theorem input_le {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) {fee charge : Retirement.Tariff}
    (aligned : Prices k xs fee charge) :
    input charge (run k xs obs) ≤ writes charge (run k xs obs) := by
  obtain ⟨reads,writes⟩ := exact_fees ord u obs aligned
  rw [reads,writes]
  have routed := Surface.latest ord u obs
  exact Nat.le_trans (Retirement.physical_le routed fee) (Retirement.input_le routed.legal fee)

#print axioms fees_from
#print axioms whole_fees
#print axioms exact_fees
#print axioms input_le
end Ticket.LSM.Descriptor
