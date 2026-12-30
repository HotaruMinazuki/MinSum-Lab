import HeapKeys

/-! A pool's outer files are stored in a leftist heap. New pools are
formed by melding old heaps and consuming just the prefix that fits.
A full heap is drained by the implementation only when that entire pool
wakes. Ordered output also drains heaps explicitly on copies. -/
namespace Ticket.Machine.Leftist
open Heap

structure Pool where
  root : Chunk
  pre : Chunk
  rest : Heap
deriving Repr

def Pool.bank (b : Pool) : Bank := ⟨b.root,b.pre,drain b.rest⟩

def Pool.main (b : Pool) : Chunk :=
  ⟨b.root.xs ++ b.pre.xs,b.root.mass+b.pre.mass,b.root.due⟩

def PoolsValid (ps : List Pool) := ∀ b ∈ ps, Valid b.rest

def fuse : List Pool → Heap
  | [] => empty
  | b::ps => meld (insert b.main b.rest) (fuse ps)

theorem fuse_ok {ps : List Pool} (valid : PoolsValid ps) : Valid (fuse ps) := by
  induction ps with
  | nil => exact True.intro
  | cons b ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    exact meld_ok (insert_ok b.main head) (ih tail)

theorem fuse_all (ps : List Pool) : (all (fuse ps)).Perm (files (ps.map Pool.bank)) := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons b ps ih =>
    rw [fuse,List.map_cons,files_cons]
    have main : (all (insert b.main b.rest)).Perm (b.main::drain b.rest) :=
      (insert_perm _ _).trans (List.Perm.cons _ (drain_perm b.rest).symm)
    exact (meld_perm _ _).trans (main.append ih)

structure Batch where
  out : IDs
  held : IDs
  carry : Nat
  start : Nat
  pool : Heap
  idle : List Pool
deriving Repr

def Batch.economic (b : Batch) : Harvest := ⟨b.out,0,b.held,b.carry,b.start,[],[]⟩

def Batch.plus (a b : Batch) : Batch :=
  ⟨a.out ++ b.out,a.held ++ b.held,a.carry+b.carry,max a.start b.start,
    meld a.pool b.pool,a.idle ++ b.idle⟩

def wake (t : Nat) (b : Pool) : Batch :=
  if b.root.due ≤ t then
    ⟨b.main.xs ++ contents (drain b.rest),[],0,t,empty,[]⟩
  else
    let parts := collectDue t b.rest
    if parts.1 = [] then ⟨[],[],0,t,empty,[b]⟩ else
      ⟨b.pre.xs ++ contents parts.1,b.root.xs,b.root.mass,b.root.due,parts.2,[]⟩

def gather (t : Nat) (fresh : IDs) : List Pool → Batch
  | [] => ⟨fresh,[],0,t,empty,[]⟩
  | b::ps => (wake t b).plus (gather t fresh ps)

structure Agrees (b : Batch) (a : Harvest) : Prop where
  heap : Valid b.pool
  valid : PoolsValid b.idle
  out : b.out = a.out
  held : b.held = a.held
  carry : b.carry = a.carry
  start : b.start = a.start
  pool : (all b.pool).Perm a.pool
  idle : b.idle.map Pool.bank = a.idle

theorem Agrees.plus {a b : Batch} {x y : Harvest} (p : Agrees a x) (q : Agrees b y) :
    Agrees (a.plus b) (x.plus y) := by
  refine ⟨meld_ok p.heap q.heap,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (p.valid c) (q.valid c)
  · simp only [Batch.plus,Harvest.plus,p.out,q.out,p.held,q.held,p.carry,q.carry,p.start,q.start]
  · simp only [Batch.plus,Harvest.plus,p.out,q.out,p.held,q.held,p.carry,q.carry,p.start,q.start]
  · simp only [Batch.plus,Harvest.plus,p.out,q.out,p.held,q.held,p.carry,q.carry,p.start,q.start]
  · simp only [Batch.plus,Harvest.plus,p.out,q.out,p.held,q.held,p.carry,q.carry,p.start,q.start]
  · exact (meld_perm _ _).trans (p.pool.append q.pool)
  · simp only [Batch.plus,Harvest.plus,List.map_append,p.idle,q.idle]

theorem Agrees.extend {b : Batch} {a : Harvest} {ps : List Pool}
    (matchOld : Agrees b a) (valid : PoolsValid ps) :
    Agrees {b with idle := b.idle ++ ps} (Stack.extend a (ps.map Pool.bank)) := by
  refine ⟨matchOld.heap,?_,matchOld.out,matchOld.held,matchOld.carry,matchOld.start,
    matchOld.pool,?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (matchOld.valid c) (valid c)
  · simp only [Stack.extend,List.map_append,matchOld.idle]

theorem Agrees.root {b : Batch} {a : Harvest} (matchOld : Agrees b a) (p : Nat → Nat)
    (t : Nat) : b.economic.root p t = a.root p t := by
  simp only [Batch.economic,Harvest.root,Harvest.finish,Harvest.limit,Harvest.weight,
    matchOld.out,matchOld.held,matchOld.carry,matchOld.start]

theorem Agrees.gate {b : Batch} {a : Harvest} (matchOld : Agrees b a) (p : Nat → Nat)
    (t : Nat) : Stack.gate b.economic p t = Stack.gate a p t := by
  simp only [Stack.gate,Batch.economic,Harvest.finish,Harvest.limit,Harvest.weight,
    matchOld.out,matchOld.carry,matchOld.start]

theorem wake_eq (t : Nat) {b : Pool} (valid : Valid b.rest) :
    Agrees (wake t b) (Harvest.wake t b.bank) := by
  have nil : PoolsValid [] := by intro a h; contradiction
  have none : Valid empty := True.intro
  have root : b.bank.root = b.root := rfl
  have rest : b.bank.rest = drain b.rest := rfl
  rw [wake,Harvest.wake,root]
  by_cases due : b.root.due ≤ t
  · rw [if_pos due,if_pos due]
    exact ⟨none,nil,rfl,rfl,rfl,rfl,List.Perm.refl _,rfl⟩
  · obtain ⟨ok,matured,later⟩ := due_eq t valid
    rw [if_neg due,if_neg due,rest]
    by_cases asleep : (collectDue t b.rest).1 = []
    · rw [if_pos asleep,← matured,if_pos asleep]
      exact ⟨none,by simpa [PoolsValid] using valid,rfl,rfl,rfl,rfl,List.Perm.refl _,rfl⟩
    · rw [if_neg asleep,← matured,if_neg asleep,← later]
      exact ⟨ok,nil,rfl,rfl,rfl,rfl,(drain_perm _).symm,rfl⟩

theorem gather_eq (t : Nat) (fresh : IDs) {ps : List Pool} (valid : PoolsValid ps) :
    Agrees (gather t fresh ps) (takeAll t fresh (ps.map Pool.bank)) := by
  induction ps with
  | nil => exact ⟨True.intro,by intro b hb; contradiction,rfl,rfl,rfl,rfl,List.Perm.refl _,rfl⟩
  | cons b ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    exact (wake_eq t first).plus (ih rest)

/-- Called on popped pools only. Any sleeping bank supplied to this
function must be within the new adoption threshold. -/
def emit (b : Batch) (p : Nat → Nat) (t : Nat) : List Pool :=
  let r := b.economic.root p t
  if r.mass = 0 then
    if r.xs = [] then [] else [⟨r,collect [],empty⟩]
  else
    let q := meld b.pool (fuse b.idle)
    let parts := consume q r.mass
    [⟨r,collect parts.1,parts.2⟩]

theorem emit_valid {b : Batch} {a : Harvest} (agree : Agrees b a) (p : Nat → Nat) (t : Nat) :
    PoolsValid (emit b p t) := by
  have ok := (consume_eq (meld_ok agree.heap (fuse_ok agree.valid))
    (b.economic.root p t).mass).1
  rw [emit]
  split
  · split <;> simp [PoolsValid,Valid]
  · simpa [PoolsValid] using ok

theorem emit_eq {b : Batch} {a : Harvest} {p : Nat → Nat} {t : Nat}
    (agree : Agrees b a) (keys : (a.saved.map lowID).Nodup)
    (quiet : Scale.Quiet (t+1) a.idle) (low : ∀ c ∈ a.idle, c.root.due ≤ Stack.gate a p t) :
    (emit b p t).map Pool.bank = a.output p t := by
  let r := a.root p t
  rw [emit,agree.root,Harvest.output,assemble]
  by_cases zero : r.mass = 0
  · have no : a.idle = [] := by
      cases h : a.idle with
      | nil => rfl
      | cons c rest =>
        have hb : c ∈ a.idle := by rw [h]; exact List.mem_cons_self
        have before := low _ hb
        have after := (quiet _ hb).1
        rw [Stack.gate,if_pos (show a.limit p = 0 from zero)] at before
        omega
    have free : (a.root p t).mass = 0 := zero
    rw [if_pos free,if_pos free,no]
    split <;> simp [Pool.bank,drain]
  · have positive : a.limit p ≠ 0 := zero
    have take : takeIn r.due a.idle = a.idle := by
      apply List.filter_eq_self.mpr
      intro c hc
      have bound := low _ hc
      rw [Stack.gate,if_neg positive] at bound
      exact decide_eq_true bound
    have gone : leave r.due a.idle = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      have early := (List.filter_eq_self.mp take) c hc
      simp [early]
    let q := meld b.pool (fuse b.idle)
    have ok : Valid q := meld_ok agree.heap (fuse_ok agree.valid)
    have old : (all (fuse b.idle)).Perm (files a.idle) := by rw [← agree.idle]; exact fuse_all _
    have perm : (all q).Perm a.saved := (meld_perm _ _).trans (agree.pool.append old)
    have rank : drain q = ranked (a.pool ++ files a.idle) := drain_ranked ok perm keys
    have part := (consume_eq ok r.mass).2
    rw [if_neg zero,if_neg zero,take,gone,← rank]
    dsimp only
    rw [part]
    rfl

#print axioms gather_eq
#print axioms emit_eq
end Ticket.Machine.Leftist

