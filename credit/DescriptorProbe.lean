import DescriptorCost

/-! Charge one point lookup per live file, and the actual block counts
of newly written files and of their complete physical sources. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Dyadic Surface

def probes (plan : List Action) := (plan.map (fun a => a.current.length)).sum

def cost (charge : Retirement.Tariff) (plan : List Action) :=
  (writes charge plan + probes plan) + input charge plan

theorem Correct.count {k : Schema} {u fresh : IDs} {A B : Path.Frame} {a : Action}
    (ok : Correct k u A fresh B a) : a.current.length = B.length := by
  obtain ⟨r,ds,fs,_⟩ := ok.files
  have sizes := congrArg List.length ds
  simp only [Action.files,table,List.length_map] at sizes
  rw [sizes,fs,List.length_map]

theorem Reports.count {k : Schema} {xs : List IDs} {i : Nat} {old : Path.Frame}
    {cs : List Path.Frame} {as : List Action} (run : Reports k xs i old cs as) :
    as.map (fun a => a.current.length) = cs.map List.length := by
  induction run with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons,head.count,ih]

theorem exact_probes {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) :
    probes (run k xs obs) = Path.reads (Latest.output k xs obs) :=
  congrArg List.sum (verified ord u obs).count

theorem exact_cost {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (u : Raw.valid xs) (obs : Answers) {fee charge : Retirement.Tariff}
    (aligned : Prices k xs fee charge) :
    let cs := Latest.output k xs obs
    cost charge (run k xs obs) = Retirement.writesFrom fee 0 [] cs + Path.reads cs +
      Retirement.actual (payload k) fee cs := by
  obtain ⟨r,w⟩ := exact_fees ord u obs aligned
  rw [cost,r,w,exact_probes ord u]

#print axioms Correct.count
#print axioms Reports.count
#print axioms exact_probes
#print axioms exact_cost
end Ticket.LSM.Descriptor
