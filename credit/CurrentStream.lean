import CurrentAction

/-! Stream execution with no historical key/stamp table. The request
identifies the current version IDs and quotation width. The responding
function is called exactly once per requested ID by the cache fill. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Machine.Leftist.View Dyadic

structure Cursor where
  live : Leftist.Controller
  directory : Directory
  cache : Cached.Cache
  files : List Handle
deriving Repr

def begin : Cursor := ⟨Leftist.start,∅,Cached.initial,[]⟩

def width (c : Cursor) (i : Nat) (fresh : IDs) :=
  Cached.request i (c.live.seen ++ fresh)

def respond (m : Directory) (c : Cursor) (i : Nat) (fresh : IDs)
    (row : Nat → Nat) : Cursor × Descriptor.Action :=
  let u := c.live.seen ++ fresh
  let a := refresh m c.cache i u row
  let live := Leftist.next c.live i fresh (Cached.lookup a)
  let out := plan a.prices c.files fresh (expose live.stack)
  (⟨live,m,a,out.1⟩,out.2)

def step (k : Schema) (c : Cursor) (i : Nat) (fresh : IDs)
    (row : Nat → Nat) : Cursor × Descriptor.Action :=
  respond (update k c.directory fresh) c i fresh row

def scan (k : Schema) (obs : Answers) (c : Cursor) (i : Nat) :
    List IDs → List Descriptor.Action
  | [] => []
  | fresh::xs =>
    let out := step k c i fresh (obs i)
    out.2 :: scan k obs out.1 (i+1) xs

def run (k : Schema) (xs : List IDs) (obs : Answers) := scan k obs begin 0 xs

def pack (ref : Descriptor.Cursor) (m : Directory) (a : Cached.Cache) : Cursor :=
  ⟨ref.heap.live,m,a,ref.files⟩

structure Sync (k : Schema) (i : Nat) (ref : Descriptor.Cursor)
    (m : Directory) (a : Cached.Cache) : Prop where
  heap : Leftist.Good i ref.heap.live
  directory : Valid k ref.heap.live.seen m
  prices : Compact k ref.heap.live.seen a ref.heap.cache
  files : Inside ref.files ref.heap.live.seen

theorem start (k : Schema) : Sync k 0 Descriptor.begin ∅ Cached.initial :=
  ⟨Leftist.start_good,empty k,initial k,by intro d hd; contradiction⟩

theorem Sync.step {k : Schema} {i : Nat} {ref : Descriptor.Cursor}
    {m : Directory} {a : Cached.Cache}
    (s : Sync k i ref m a) {xs : List IDs} (ord : Ordered k xs)
    {fresh : IDs} (nd : (ref.heap.live.seen ++ fresh).Nodup)
    (sub : ref.heap.live.seen ++ fresh ⊆ xs.flatten) (row : Nat → Nat) :
    let u := ref.heap.live.seen ++ fresh
    let dir := update k m fresh
    let price := refresh dir a i u row
    let out := Descriptor.step k ref i fresh row
    step k (pack ref m a) i fresh row = (pack out.1 dir price,out.2) ∧
      Sync k (i+1) out.1 dir price := by
  intro u dir price out
  have directory : Valid k u dir := s.directory.update fresh
  let full := Cached.refresh ref.heap.cache i u row
  let fee := Cached.adjusted (some k) u (Cached.lookup full)
  have prices : Compact k u price full := s.prices.next directory ord sub i row
  have lookup : Cached.lookup price = fee := prices.lookup
  let live := Leftist.next ref.heap.live i fresh fee
  have good : Leftist.Good (i+1) live := (Leftist.next_eq s.heap nd fee).2
  let V := expose live.stack
  have old : Inside ref.files u := fun d hd _ hx => List.mem_append_left _ (s.files d hd hx)
  have within : ∀ H ∈ V, H ⊆ u := Quick.exposed good
  have covered : Complete k u price.prices := refresh_iff directory ord sub _ _ _
  have result := covered.plan old (show fresh ⊆ u from fun _ h => List.mem_append_right _ h) within
  refine ⟨?_,⟨good,directory,prices,?_⟩⟩
  · change
      (Cursor.mk (Leftist.next ref.heap.live i fresh (Cached.lookup price)) dir price
        (plan price.prices ref.files fresh
          (expose (Leftist.next ref.heap.live i fresh (Cached.lookup price)).stack)).1,
        (plan price.prices ref.files fresh
          (expose (Leftist.next ref.heap.live i fresh (Cached.lookup price)).stack)).2) = _
    rw [lookup,result]
    rfl
  · change Inside (Descriptor.next k u ref.files V) u
    intro d hd
    obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hd
    rw [Descriptor.next_members]
    exact within _ hH

theorem scan_eq {k : Schema} {i : Nat} {ref : Descriptor.Cursor}
    {m : Directory} {a : Cached.Cache} (s : Sync k i ref m a)
    {xs rem : List IDs} (ord : Ordered k xs)
    (nd : (ref.heap.live.seen ++ rem.flatten).Nodup)
    (sub : ref.heap.live.seen ++ rem.flatten ⊆ xs.flatten) (obs : Answers) :
    scan k obs (pack ref m a) i rem = Descriptor.scan k obs ref i rem := by
  induction rem generalizing i ref m a with
  | nil => rfl
  | cons fresh rem ih =>
    obtain ⟨now,later⟩ := Leftist.split_ids nd
    rw [List.flatten_cons,← List.append_assoc] at sub
    have seen := fun x h => sub (a:=x) (List.mem_append_left _ h)
    obtain ⟨eq,next⟩ := s.step ord now (fun x => seen x) (obs i)
    rw [scan,Descriptor.scan,eq]
    exact congrArg (List.cons _) (ih next later sub)

theorem run_eq {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (valid : Raw.valid xs) (obs : Answers) :
    run k xs obs = Descriptor.run k xs obs :=
  scan_eq (start k) ord (rem:=xs) valid (List.Subset.refl _) obs

theorem verified {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (valid : Raw.valid xs) (obs : Answers) :
    Descriptor.Reports k xs 0 [] (Latest.output k xs obs) (run k xs obs) := by
  rw [run_eq ord valid]
  exact Descriptor.verified ord valid obs

theorem cost {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (valid : Raw.valid xs) (obs : Answers) {fee charge : Retirement.Tariff}
    (pay : Descriptor.Prices k xs fee charge) :
    let cs := Latest.output k xs obs
    Descriptor.cost charge (run k xs obs) =
      Retirement.writesFrom fee 0 [] cs + Path.reads cs + Retirement.actual (Surface.payload k) fee cs := by
  rw [run_eq ord valid]
  exact Descriptor.exact_cost ord valid obs pay

#print axioms Sync.step
#print axioms scan_eq
#print axioms run_eq
#print axioms verified
#print axioms cost
end Ticket.LSM.Current
