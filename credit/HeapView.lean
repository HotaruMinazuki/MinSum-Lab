import HeapLive

/-! Snapshots in heap order. The accumulator visits one node per outer
file, without sorting or modifying the heap. The equivalence relation
allows each frame to reorder its files independently. -/
namespace Ticket.Machine.Leftist.View
open Raw.Fractional Heap

def walk : Heap → Path.Frame → Path.Frame
  | Heap.empty, acc => acc
  | node _ x l r, acc => x.file.xs :: walk l (walk r acc)

def expose : Deck → Path.Frame
  | [] => []
  | h::s => h.pool.main.xs :: walk h.pool.rest (expose s)

theorem walk_eq (h : Heap) (acc : Path.Frame) :
    walk h acc = (all h).map Chunk.xs ++ acc := by
  induction h generalizing acc with
  | empty => rfl
  | node _ x l r il ir =>
    simp only [walk,il,ir,all,List.map_cons,List.map_append,List.cons_append,List.append_assoc]

theorem expose_perm (s : Deck) : (expose s).Perm (cover (banks s)) := by
  induction s with
  | nil => exact List.Perm.nil
  | cons h s ih =>
    rw [expose,walk_eq]
    change (h.pool.main.xs :: ((all h.pool.rest).map Chunk.xs ++ expose s)).Perm
      (cover (h.pool.bank::banks s))
    rw [cover,files_cons,List.map_cons,List.map_append]
    exact List.Perm.cons _ (((drain_perm h.pool.rest).symm.map Chunk.xs).append ih)

def walkVisits : Heap → Nat
  | Heap.empty => 1
  | node _ _ l r => 1 + walkVisits l + walkVisits r

def visits : Deck → Nat
  | [] => 1
  | h::s => 1 + walkVisits h.pool.rest + visits s

theorem walk_visits (h : Heap) : walkVisits h = 2*size h+1 := by
  induction h with
  | empty => rfl
  | node _ _ l r il ir =>
    rw [walkVisits,size,il,ir]
    omega

theorem expose_visits (s : Deck) : visits s = 2*(expose s).length+1 := by
  induction s with
  | nil => rfl
  | cons h s ih =>
    rw [visits,walk_visits,ih,expose,List.length_cons,walk_eq,List.length_append,
      List.length_map,size_all]
    omega

inductive Reorder : List Path.Frame → List Path.Frame → Prop
  | nil : Reorder [] []
  | cons {a b : Path.Frame} {as bs : List Path.Frame} :
      a.Perm b → Reorder as bs → Reorder (a::as) (b::bs)

theorem seen_eq {a b : Path.Frame} (h : a.Perm b) (f : Path.File) :
    Path.Seen f a ↔ Path.Seen f b :=
  ⟨fun ⟨x,hx,hf⟩ => ⟨x,h.subset hx,hf⟩,fun ⟨x,hx,hf⟩ => ⟨x,h.symm.subset hx,hf⟩⟩

theorem new_perm {x y a b : Path.Frame} (prev : x.Perm y) (now : a.Perm b) :
    (Path.New x a).Perm (Path.New y b) := by
  simp only [Path.New,seen_eq prev]
  exact now.filter _

theorem valid_at {p : Path.Input} {i : Nat} {a b : Path.Frame} (now : a.Perm b)
    (ok : Path.OriginalAt p i b) : Path.OriginalAt p i a := by
  obtain ⟨unique,sets,full⟩ := ok
  refine ⟨List.Perm.pairwise now.symm unique (fun h eq => h (Path.Same.symm eq)),
    fun f hf => sets f (now.subset hf),?_⟩
  intro x
  rw [full]
  exact ⟨fun ⟨f,hf,hx⟩ => ⟨f,now.symm.subset hf,hx⟩,
    fun ⟨f,hf,hx⟩ => ⟨f,now.subset hf,hx⟩⟩

theorem Reorder.legal {as bs : List Path.Frame} (eq : Reorder as bs) {p : Path.Input}
    {i : Nat} (good : Path.OriginalFrom p i bs) :
    as.length = bs.length ∧ Path.OriginalFrom p i as := by
  induction eq generalizing i with
  | nil => exact ⟨rfl,trivial⟩
  | cons now _ ih =>
    obtain ⟨len,ok⟩ := ih good.2
    exact ⟨congrArg Nat.succ len,valid_at now good.1,ok⟩

theorem Reorder.covers {as bs : List Path.Frame} (eq : Reorder as bs) {xs : List IDs}
    (good : Raw.Covers xs bs) : Raw.Covers xs as := by
  have ok := (Raw.fixed_original (weight:=fun _ => 0)).mpr good
  obtain ⟨len,sub⟩ := eq.legal ok.2
  exact Raw.fixed_original.mp ⟨ok.1.trans len.symm,sub⟩

theorem Reorder.reads {as bs : List Path.Frame} (eq : Reorder as bs) :
    Path.reads as = Path.reads bs := by
  induction eq with
  | nil => rfl
  | cons now _ ih => unfold Path.reads at *; simp only [List.map_cons,List.sum_cons,ih,now.length_eq]

theorem Reorder.build {as bs : List Path.Frame} (eq : Reorder as bs) (p : Path.Input)
    (i : Nat) {x y : Path.Frame} (prev : x.Perm y) :
    Path.buildFrom p i x as = Path.buildFrom p i y bs := by
  induction eq generalizing i x y with
  | nil => rfl
  | cons now _ ih =>
    rw [Path.buildFrom,Path.buildFrom]
    have head := total_perm (fun f : IDs => (f.map (p.price i)).sum) (new_perm prev now)
    unfold total at head
    rw [head,ih _ now]

theorem Reorder.score {as bs : List Path.Frame} (eq : Reorder as bs) (p : Path.Input) (q : Nat) :
    Raw.score p q as = Raw.score p q bs := by
  rw [Raw.score,Raw.score,Path.build,Path.build,eq.build p 0 List.Perm.nil,eq.reads]

theorem Reorder.competitive {as bs : List Path.Frame} (eq : Reorder as bs)
    {xs : List IDs} {p : Path.Input} {q : Nat} (ok : Raw.Competitive xs p q bs) :
    Raw.Competitive xs p q as := by
  refine ⟨eq.covers ok.1,fun cmp hc => ?_⟩
  rw [eq.score]
  exact ok.2 cmp hc

def frames (p : Tape) (i : Nat) (c : Controller) : List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let r := next c i fresh (p i)
    expose r.stack :: frames p (i+1) r xs

def online (xs : List IDs) (p : Tape) := frames p 0 start xs

theorem frames_perm (p : Tape) (i : Nat) (c : Controller) (xs : List IDs) :
    Reorder (frames p i c xs) (Leftist.frames p i c xs) := by
  induction xs generalizing i c with
  | nil => exact .nil
  | cons fresh xs ih => exact .cons (expose_perm _) (ih _ _)

theorem online_perm (xs : List IDs) (p : Tape) :
    Reorder (online xs p) (Leftist.online xs p) :=
  frames_perm p 0 start xs

theorem five {xs : List IDs} {p : Tape} (unique : Raw.valid xs) (fall : Decreasing xs p) :
    Raw.Competitive xs (Raw.dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (online xs p) :=
  (online_perm xs p).competitive (Leftist.five unique fall)

#print axioms expose_perm
#print axioms expose_visits
#print axioms Reorder.score
#print axioms Reorder.covers
#print axioms online_perm
#print axioms five
end Ticket.Machine.Leftist.View

