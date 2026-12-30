import DescriptorKeep

/-! A compaction action refers only to live output handles, old handles
to keep, and whole sources to read. No logical surface is computed. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

structure Job where
  target : IDs
  read : List File
  batch : Bool
deriving Repr, DecidableEq

structure Action where
  current : List (File × Option File)
  tasks : List Job
deriving Repr, DecidableEq

def makeJob (k : Schema) (u : IDs) (ds : List File) (fresh H : IDs) : Job :=
  ⟨H,inputs k u ds H,picked fresh H && alive k u fresh⟩

def action (k : Schema) (u : IDs) (ds : List File) (fresh : IDs) (V : Path.Frame) : Action :=
  ⟨(V.filter (alive k u)).map (fun H => (nextFile k u ds H,keeper k u ds H)),
    (builds k u ds V).map (makeJob k u ds fresh)⟩

def Action.files (out : Action) := out.current.map Prod.fst
def Action.missing (out : Action) :=
  (out.current.filter (fun p => p.2.isNone)).map (fun p => p.1.members)

theorem next_members (k : Schema) (u : IDs) (ds : List File) (H : IDs) :
    (nextFile k u ds H).members = H := by
  rw [nextFile]; split <;> rfl

theorem action_files (k : Schema) (u : IDs) (ds : List File) (fresh : IDs) (V : Path.Frame) :
    (action k u ds fresh V).files = active k u (next k u ds V) := by
  simp only [action,Action.files,active,next,List.map_map,List.filter_map,Function.comp_def,
    next_members]

theorem action_missing (k : Schema) (u : IDs) (ds : List File) (fresh : IDs) (V : Path.Frame) :
    (action k u ds fresh V).missing = (action k u ds fresh V).tasks.map Job.target := by
  simp only [action,Action.missing,List.filter_map,List.filter_filter,List.map_map,
    Function.comp_def,next_members,builds,makeJob]
  apply congrArg (List.map (fun H : IDs => H))
  apply List.filter_congr
  intro H _
  by_cases live : alive k u H = true
  · apply Bool.eq_iff_iff.mpr
    simpa only [live,Bool.and_true,Option.isNone_iff_eq_none] using
      (keeper_none (ds:=ds) live)
  · simp [write,Bool.eq_false_iff.mpr live]

structure Correct (k : Schema) (u : IDs) (A : Path.Frame) (fresh : IDs) (B : Path.Frame)
    (out : Action) : Prop where
  files : Describes k out.files B
  missing : out.missing = out.tasks.map Job.target
  born : out.tasks.map (fun j => frozen k u j.target) = Path.New A B
  jobs : ∀ j ∈ out.tasks, Describes k j.read
    (Retirement.sources (payload k) A (frozen k u j.target)) ∧
      (j.batch = true ↔ Touches k fresh (frozen k u j.target))
  reused : ∀ d e, (d,some e) ∈ out.current →
    ∃ f ∈ A, Bound k e f ∧ ∃ g ∈ B, Bound k d g ∧ Path.Same f g

theorem Ready.correct {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot} {V : Path.Frame}
    (ok : Ready k xs i r V) {fresh : IDs} (batch : Intact fresh V) :
    Correct k (arrived xs i) (Discard.prune k (xs.take i).flatten (display r)) fresh
      (Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V)))
      (action k (arrived xs i) (table k r) fresh V) := by
  refine ⟨?_,action_missing _ _ _ _ _,?_,?_,?_⟩
  · rw [action_files]; exact ok.after
  · simp only [action,List.map_map]
    exact ok.writes
  · intro j hj
    obtain ⟨H,created,rfl⟩ := List.mem_map.mp hj
    have hH := (List.mem_filter.mp created).1
    exact ⟨ok.reads hH,batch_iff ok.ordered (arrived_sub xs i) batch ok.partition hH (ok.contains H hH)⟩
  · intro d e mem
    obtain ⟨H,present,eq⟩ := List.mem_map.mp mem
    obtain ⟨hH,live⟩ := List.mem_filter.mp present
    obtain ⟨rfl,pointer⟩ := Prod.mk.inj eq
    exact (ok.kept hH live pointer).2

theorem Correct.job {k : Schema} {u fresh : IDs} {A B : Path.Frame} {out : Action}
    (ok : Correct k u A fresh B out) {j : Job} (hj : j ∈ out.tasks) :
    frozen k u j.target ∈ Path.New A B := by
  rw [← ok.born]
  exact List.mem_map_of_mem hj

theorem Correct.realize {k : Schema} {u fresh : IDs} {A B : Path.Frame} {out : Action}
    (ok : Correct k (u ++ fresh) A fresh B out) (stage : Stage k u A fresh B)
    {j : Job} (hj : j ∈ out.tasks) :
    ∃ r, j.read = table k r ∧ (∀ a ∈ r, payload k a.surface ⊆ a.shadow) ∧
      ∀ x, x ∈ payload k (frozen k (u ++ fresh) j.target) ↔
      ((j.batch = true ∧ x ∈ fresh) ∨ x ∈ (r.map Slot.surface).flatMap (payload k)) ∧
      Fresh k (u ++ fresh) x := by
  obtain ⟨⟨r,ds,sources,bound⟩,batch⟩ := ok.jobs _ hj
  refine ⟨r,ds,bound,?_⟩
  intro x
  rw [stage.realize (ok.job hj),batch,← sources]
  simp only [Sources,List.mem_flatMap,Retirement.sources,List.mem_filter,decide_eq_true_eq,
    Retirement.Hit,Touches]
  constructor
  · rintro ⟨newHere|⟨f,hf,hit,xf⟩,live⟩
    · exact ⟨Or.inl newHere,live⟩
    · exact ⟨Or.inr ⟨f,⟨hf,hit⟩,xf⟩,live⟩
  · rintro ⟨newHere|⟨f,⟨hf,hit⟩,xf⟩,live⟩
    · exact ⟨Or.inl newHere,live⟩
    · exact ⟨Or.inr ⟨f,hf,hit,xf⟩,live⟩

#print axioms action_files
#print axioms action_missing
#print axioms Ready.correct
#print axioms Correct.realize
end Ticket.LSM.Descriptor
