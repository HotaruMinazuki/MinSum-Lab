import CurrentCount

/-! The descriptor layer consumes a table of current version IDs,
previous handles and the virtual partition. It has no key oracle. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Dyadic Descriptor Surface

structure Target where
  now : Handle
  keep : Option Handle
  live : Nat
deriving Repr

def planOne (m : Cached.Table) (ds : List Handle) (stats : List Counted) (H : IDs) : Target :=
  let n := total m H
  ⟨recorded ds H n,choose ds stats H n,n⟩

def task (stats : List Counted) (fresh : IDs) (used : Bool) (q : Target) : Job :=
  ⟨q.now.members,readFiles stats q.now.members,picked fresh q.now.members && used⟩

def plan (m : Cached.Table) (ds : List Handle) (fresh : IDs) (V : Path.Frame) :
    List Handle × Action :=
  let stats := countAll m ds
  let all := V.map (planOne m ds stats)
  let live := all.filter (fun q => decide (q.live ≠ 0))
  let create := live.filter (fun q => q.keep.isNone)
  let batch := decide (total m fresh ≠ 0)
  (all.map Target.now,
    ⟨live.map (fun q => (q.now,q.keep)),create.map (task stats fresh batch)⟩)

theorem wanted_iff (k : Schema) (u H : IDs) (ds : List Handle) :
    ((keeper k u ds H).isNone && Descriptor.alive k u H) = write k u ds H := by
  by_cases live : Descriptor.alive k u H = true
  · apply Bool.eq_iff_iff.mpr
    simp only [live,Bool.and_true,Option.isNone_iff_eq_none]
    exact keeper_none live
  · simp [write,Bool.eq_false_iff.mpr live]

theorem Complete.plan {k : Schema} {u fresh : IDs} {m : Cached.Table}
    {ds : List Handle} {V : Path.Frame} (ok : Complete k u m)
    (inside : Inside ds u) (add : fresh ⊆ u) (sub : ∀ H ∈ V, H ⊆ u) :
    plan m ds fresh V = (Descriptor.next k u ds V,action k u ds fresh V) := by
  let stats := countAll m ds
  let make := planOne m ds stats
  have filed : ∀ H ∈ V, make H = ⟨nextFile k u ds H,keeper k u ds H,total m H⟩ := by
    intro H hH
    simp only [make,planOne,stats,ok.recorded (sub _ hH),ok.choose inside (sub _ hH)]
  have eq : ((V.map make).filter (fun q => decide (q.live ≠ 0))) =
      (V.filter (Descriptor.alive k u)).map make := by
    rw [List.filter_map]
    apply congrArg (List.map make)
    apply List.filter_congr
    intro H hH
    exact ok.alive (sub _ hH)
  have build : (((V.filter (Descriptor.alive k u)).map make).filter (fun q => q.keep.isNone)) =
      (builds k u ds V).map make := by
    rw [List.filter_map,List.filter_filter,builds]
    apply congrArg (List.map make)
    apply List.filter_congr
    intro H hH
    simp only [Function.comp_apply,filed H hH,wanted_iff]
  change ((V.map make).map Target.now,
      Action.mk (((V.map make).filter (fun q => decide (q.live ≠ 0))).map
        (fun q => (q.now,q.keep)))
        ((((V.map make).filter (fun q => decide (q.live ≠ 0))).filter
          (fun q => q.keep.isNone)).map (task stats fresh (decide (total m fresh ≠ 0))))) = _
  rw [eq,build,List.map_map,List.map_map,List.map_map]
  apply Prod.ext
  · exact List.map_congr_left (fun H hH => congrArg Target.now (filed H hH))
  · suffices same : ((V.filter (Descriptor.alive k u)).map ((fun q : Target => (q.now,q.keep)) ∘ make)) =
        (V.filter (Descriptor.alive k u)).map (fun H => (nextFile k u ds H,keeper k u ds H)) ∧
        (builds k u ds V).map (task stats fresh (decide (total m fresh ≠ 0)) ∘ make) =
          (builds k u ds V).map (makeJob k u ds fresh) by
      simp only [action,same.1,same.2]
    constructor
    · apply List.map_congr_left
      intro H hit
      simp only [Function.comp_apply,filed H (List.mem_filter.mp hit).1]
    · apply List.map_congr_left
      intro H hit
      simp only [Function.comp_apply,filed H (List.mem_filter.mp hit).1,task,next_members,stats,
        ok.read inside,ok.alive add,makeJob]

#print axioms Complete.plan
end Ticket.LSM.Current
