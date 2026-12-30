import Run

/-! A per-(version,height) ledger. Imported column comparison has arbitrary
    overlapping sets, and does not constrain the order of the online files. -/
namespace Ticket.Threshold
open Machine

abbrev Tag := Nat × Nat

def tag (a : Mark) : Tag := (a.x,a.height)

def Distinct (as : List Mark) := (as.map tag).Nodup

def Mint (t : Nat) : Nat → List Tag → List Mark
  | _,[] => []
  | s,k::ks => ⟨k.1,k.2,t,s,false⟩ :: Mint t (s+1) ks

@[simp] theorem mint_tags (t s : Nat) (ks : List Tag) :
    (Mint t s ks).map tag = ks := by
  induction ks generalizing s <;> simp [Mint,tag, *]

@[simp] theorem mint_size (t s : Nat) (ks : List Tag) :
    (Mint t s ks).length = ks.length := by
  have eq := congrArg List.length (mint_tags t s ks)
  simpa only [List.length_map] using eq

theorem mint_mem {s t : Nat} {ks : List Tag} {a : Mark} (h : a ∈ Mint t s ks) :
    tag a ∈ ks ∧ a.issued=t ∧ a.zero=false ∧ s ≤ a.tick ∧ a.tick < s+ks.length := by
  induction ks generalizing s with
  | nil => simp [Mint] at h
  | cons k ks ih =>
    rw [Mint,List.mem_cons] at h
    rcases h with rfl|tail
    · simp [tag]
    · obtain ⟨a,b,c,d,e⟩ := ih tail
      exact ⟨List.mem_cons_of_mem _ a,b,c,by omega,by simp; omega⟩

theorem mint_different {s t : Nat} {ks : List Tag} (nd : ks.Nodup) :
    (Mint t s ks).Pairwise Different := by
  induction ks generalizing s with
  | nil => simp [Mint]
  | cons k ks ih =>
    obtain ⟨first,later⟩ := List.nodup_cons.mp nd
    rw [Mint,List.pairwise_cons]
    refine ⟨?_,ih later⟩
    intro a ha
    obtain ⟨key,_,_,lo,_⟩ := mint_mem ha
    refine ⟨?_,?_⟩
    · change s ≠ a.tick
      omega
    · intro x y
      have eq : tag a = k := Prod.ext x.symm y.symm
      exact first (eq ▸ key)

def Group (m : Model) (h : List Mark) :=
  (∀ a ∈ h, Eligible m a) ∧ h.Pairwise (Ordered m)

structure More (m : Model) (h z : List Mark) : Prop where
  valid : Group m z
  order : ∀ a ∈ h, ∀ b ∈ z, Ordered m a b

theorem More.nil (m : Model) (h : List Mark) : More m h [] := by
  constructor <;> simp [Group]

theorem More.append {m : Model} {h z : List Mark}
    (prev : Group m h) (later : More m h z) : Group m (h++z) := by
  constructor
  · intro a mem
    rcases List.mem_append.mp mem with h1|h2
    · exact prev.1 a h1
    · exact later.valid.1 a h2
  · exact List.pairwise_append.mpr ⟨prev.2,later.valid.2,later.order⟩

theorem More.then {m : Model} {h x y : List Mark}
    (p : More m h x) (q : More m (h++x) y) : More m h (x++y) := by
  have q' : More m x y :=
    ⟨q.valid,fun a ha => q.order a (List.mem_append_right _ ha)⟩
  refine ⟨q'.append p.valid,?_⟩
  intro a ha b hb
  rcases List.mem_append.mp hb with f|r
  · exact p.order a ha b f
  · exact q.order a (List.mem_append_left _ ha) b r

def Open (m : Model) (h : List Mark) (t s : Nat) (k : Tag) :=
  m.born k.1 ≤ t ∧ k.2 < m.price t k.1 ∧
  (∀ a ∈ h, tag a = k → a.tick<t) ∧
  (∀ a ∈ h, m.born k.1 ≤ a.issued → a.tick<s)

theorem mint_more {m : Model} {h : List Mark} {t s : Nat} {ks : List Tag}
    (stop : t < m.horizon) (late : t ≤ s) (nd : ks.Nodup)
    (ready : ∀ k ∈ ks, Open m h t s k) : More m h (Mint t s ks) := by
  constructor
  · constructor
    · intro a ha
      obtain ⟨key,eq,z,lo,_⟩ := mint_mem ha
      obtain ⟨b,w,_⟩ := ready _ key
      simp only [Eligible,eq,z,tag] at *
      simp [b,w,stop,show t ≤ a.tick by omega]
    · refine List.Pairwise.imp ?_ (mint_different nd)
      intro a b ne
      exact ⟨fun _ _ ex ey => False.elim (ne.2 ex ey),fun e => False.elim (ne.1 e)⟩
  · intro a ha b hb
    obtain ⟨key,eq,_,lo,_⟩ := mint_mem hb
    obtain ⟨_,_,rel,guard⟩ := ready _ key
    constructor
    · intro _ _ ex ey
      rw [eq]
      exact rel a ha (Prod.ext ex ey)
    · intro same
      apply Nat.lt_of_not_ge
      intro bad
      have before := guard a ha bad
      omega

theorem group_bound {m : Model} {h : List Mark} (ok : Group m h)
    {cs : List Column} (comp : Cover m cs) : h.length ≤ cost m cs := by
  have valid : ∀ a ∈ h.map (receipt m), Sound m a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact receipt_ok (ok.1 b hb)
  have apart : (h.map (receipt m)).Pairwise (Apart m) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb ord =>
      ordered_receipts (ok.1 a ha) (ok.1 b hb) ord) ok.2
  simpa using dual m cs _ comp valid apart

/-! A certified stream contains only the local change and actual
    one-tick rent. It makes no reference to a comparator. -/
inductive Stream (m : Model) (q : Nat) :
    Nat → Path.Frame → Nat → List Mark → List Path.Frame → Prop
  | nil (t b : Nat) (old : Path.Frame) (h : List Mark) :
      Stream m q t old b h []
  | cons {t b c : Nat} {old frame : Path.Frame} {h z : List Mark}
      {tail : List Path.Frame}
      (legal : Path.FrameOK m 1 t frame)
      (quiet : t%q ≠ 0 → frame.length ≤ old.length)
      (marks : More m h z)
      (localCost : Path.charge m 1 t old frame + c ≤ b+3*z.length)
      (later : Stream m q (t+1) frame c (h++z) tail) :
      Stream m q t old b h (frame::tail)

theorem sum_stream {m : Model} {q t b : Nat} {old : Path.Frame}
    {h : List Mark} {cs : List Path.Frame}
    (tr : Stream m q t old b h cs) (start : Group m h) :
    Path.Complete m 1 t cs ∧ Contracts q t old cs ∧
    ∃ zs, Group m zs ∧
      Path.totalFrom m 1 t old cs+3*h.length ≤ b+3*zs.length := by
  induction tr with
  | nil =>
    exact ⟨True.intro,True.intro,_,start,by simp [Path.totalFrom]⟩
  | @cons t b c old frame h z tail legal quiet marks localCost later ih =>
    obtain ⟨ok,down,zs,issued,cost⟩ := ih (marks.append start)
    rw [List.length_append] at cost
    rw [Path.Complete,Contracts,Path.totalFrom]
    exact ⟨⟨legal,ok⟩,⟨quiet,down⟩,zs,issued,by omega⟩

theorem grid_three {p : Path.Input} {q : Nat} {cs : List Path.Frame}
    (pos : 0<q)
    (tr : Stream (p.grid q pos) q 0 [] 0 [] cs)
    (size : cs.length = p.steps*q) :
    Path.Original p (Path.sample q p.steps cs) ∧
    ∀ cmp, Path.Original p cmp →
      Path.build p (Path.sample q p.steps cs)+Path.reads (Path.sample q p.steps cs)*q ≤
      3*(Path.build p cmp+Path.reads cmp*q) := by
  obtain ⟨complete,down,log,usable,ledger⟩ := sum_stream tr (by simp [Group])
  have legal : Path.Legal (p.grid q pos) 1 cs := ⟨by decide,by simpa using size.symm,complete⟩
  have contracts := contracts_intra down
  obtain ⟨good,_,_⟩ := Path.sample_bound legal contracts
  refine ⟨good,?_⟩
  intro cmp covers
  obtain ⟨cover,eq⟩ := Path.grid_bridge pos covers
  have lower := group_bound usable cover
  have invoice := Path.sample_total legal contracts
  change Path.total (p.grid q pos) 1 cs + 3*0 ≤ 0+3*log.length at ledger
  rw [eq] at lower
  omega

#print axioms mint_more
#print axioms group_bound
#print axioms sum_stream
#print axioms grid_three

end Ticket.Threshold
