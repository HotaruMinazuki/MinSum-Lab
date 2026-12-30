import TSPlan

/-! The first service action and the scan are issued at the same clock
    position. Their outputs have disjoint service times and are retained
    in distinct unit positions of the final files. -/
namespace Ticket.Threshold
open Machine

def addMarks (x : Log) (r : Out) : Out := ⟨r.pools,x++r.marks⟩

structure Safe (m : Model) (h : Log) (t : Nat) (z : Out) : Prop where
  fit : OK m (h++z.marks) t z.pools
  issued : More m h z.marks
  time : ∀ a ∈ z.marks, a.issued=t

structure Action (m : Model) (h : Log) (t : Nat) (xs : IDs)
    (ps : List Pool) (z : Out) : Prop extends Safe m h t z where
  inventory : (ids (fs z.pools)).Perm (xs++ids (fs ps))
  count : (fs z.pools).length ≤ xs.length+(fs ps).length
  funds : ∀ pay : IDs → Nat, (∀ k, pay k ≤ total (m.price t) k) →
    fee pay (fs z.pools)+phi t z.pools ≤ fee pay (fs ps)+phi t ps+3*z.marks.length

variable {m : Model} {h x : Log} {t : Nat} {a : Site} {z u : Out}
  {xs : IDs} {ps : List Pool}

theorem Solved.close (ok : Solved m h t a z) (nd : (ids a.stock).Nodup)
    (given : More m h x)
    (times : ∀ b ∈ x, b.issued=t ∧ b.tick<a.base.due)
    (kept : ∀ b ∈ x, b ∈ a.base.jobs) :
    Safe m h t (addMarks x z) := by
  have distinct := ok.inventory.symm.nodup nd
  have present : ∀ b ∈ x++z.marks, b ∈ jobs (fs z.pools) := by
    intro b hb
    apply ok.retained
    rcases List.mem_append.mp hb with p|q
    · exact List.mem_append_left _ (kept b p)
    · exact List.mem_append_right _ q
  have older : ∀ b ∈ x, ∀ p ∈ z.pools, b.tick < p.cap :=
    fun b hb p hp => Nat.lt_of_lt_of_le (times b hb).2 (ok.guards p hp)
  have carried : ∀ b ∈ x++z.marks, ∀ p ∈ z.pools, b.tick < p.cap := by
    intro b hb
    rcases List.mem_append.mp hb with f|r
    · exact older _ f
    · exact (ok.written _ r).2.2
  refine ⟨ok.fit.extend distinct present carried,?_,?_⟩
  · apply given.then
    refine ⟨ok.issued.valid,?_⟩
    intro b hb c hc
    rcases List.mem_append.mp hb with past|current
    · exact ok.issued.order b past c hc
    have gap := Nat.lt_of_lt_of_le (times _ current).2 (ok.written _ hc).2.1
    refine ⟨?_,fun eq => False.elim (Nat.ne_of_lt gap eq)⟩
    intro _ _ ex ey
    have same := unique_tag (distinct_all ok.fit distinct)
      (present _ (List.mem_append_left _ current))
      (present _ (List.mem_append_right _ hc)) (Prod.ext ex ey)
    exact False.elim (Nat.ne_of_lt gap (congrArg Mark.tick same))
  · intro b hb
    rcases List.mem_append.mp hb with p|q
    · exact (times _ p).1
    · exact (ok.written _ q).1

theorem Action.wait (ok : OK m h t ps) : Action m h t [] ps ⟨ps,[]⟩ := by
  refine ⟨⟨?_,More.nil _ _,by simp⟩,?_,?_,?_⟩ <;> simp [ok]

def combine (z u : Out) := addMarks z.marks u

theorem Action.then (p : Action m h t xs ps z)
    (q : Action m (h++z.marks) t [] z.pools u) :
    Action m h t xs ps (combine z u) := by
  have valid : OK m (h++(z.marks++u.marks)) t u.pools := by
    rw [← List.append_assoc]
    exact q.fit
  refine ⟨⟨valid,p.issued.then q.issued,?_⟩,q.inventory.trans p.inventory,?_,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with p1|p2
    · exact p.time _ p1
    · exact q.time _ p2
  · have c := q.count
    change (fs u.pools).length ≤ _
    have b := p.count
    simp only [List.length_nil] at c
    omega
  · intro pay bound
    have c := q.funds pay bound
    have b := p.funds pay bound
    simp only [combine,addMarks,List.length_append]
    omega

theorem Action.unique (ok : Action m h t xs ps z)
    (nd : (xs++ids (fs ps)).Nodup) : (ids (fs z.pools)).Nodup :=
  ok.inventory.symm.nodup nd

theorem Action.actual (ok : Action m h t xs ps z) :
    Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) + phi t z.pools ≤
      phi t ps+3*z.marks.length+(fs z.pools).length := by
  have recd := ok.funds (newFee (m.price t) (output (fs ps))) (by
    intro k
    unfold newFee
    split <;> omega)
  have zero : fee (newFee (m.price t) (output (fs ps))) (fs ps)=0 := by
    apply Path.sum_zero
    intro f hf
    have seen : Path.Seen f.ids (output (fs ps)) :=
      ⟨f.ids,List.mem_map.mpr ⟨f,hf,rfl⟩,Path.Same.refl _⟩
    simp [newFee,seen]
  rw [zero,actual_fee] at recd
  have eq : Path.filePrice m 1 t = total (m.price t) := by
    funext k
    simp [Path.filePrice,total]
  rw [Path.charge,eq,Nat.mul_one]
  change total (total (m.price t)) _+(output _).length+_ ≤ _
  rw [show (output (fs z.pools)).length=(fs z.pools).length by simp [output]]
  omega

#print axioms Solved.close
#print axioms Action.then
#print axioms Action.actual
end Ticket.Threshold
