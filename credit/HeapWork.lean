import HeapLive

/-! Static call counts for the controller. This audit excludes requests
to display the entire sorted file inventory, price lookup and grid scaling.
An extracted heap root performs one child meld. No meld is needed to
inspect a node, push a ready-built pool or update a suffix minimum. -/
namespace Ticket.Machine.Leftist.Cost
open Leftist Heap

def drainCalls : Heap → Nat
  | empty => 0
  | node _ _ l r => 1 + drainCalls (meld l r)
termination_by h => size h
decreasing_by exact pop_small _ _ _ _

def dueCalls (t : Nat) : Heap → Nat
  | empty => 0
  | node _ x l r =>
    if x.file.due ≤ t then 1 + dueCalls t (meld l r) else 0
termination_by h => size h
decreasing_by exact pop_small _ _ _ _

def packCalls : Heap → Nat → Nat
  | empty,_ => 0
  | node _ x l r,n =>
    if x.file.mass < n then 1 + packCalls (meld l r) (n-x.file.mass) else 0
termination_by h _ => size h
decreasing_by exact pop_small _ _ _ _

theorem drain_count (h : Heap) : drainCalls h = (drain h).length := by
  induction h using drain.induct with
  | case1 => rw [drainCalls,drain,List.length_nil]
  | case2 i x l r ih => rw [drainCalls,drain,List.length_cons,ih,Nat.add_comm]

theorem due_count (t : Nat) (h : Heap) :
    dueCalls t h = (collectDue t h).1.length := by
  induction h using drain.induct with
  | case1 => rw [dueCalls,collectDue]; rfl
  | case2 i x l r ih =>
    rw [dueCalls,collectDue]
    split
    · simp only [ih,List.length_cons,Nat.add_comm]
    · rfl

theorem pack_count (h : Heap) (n : Nat) :
    packCalls h n = (consume h n).1.length := by
  induction h using drain.induct generalizing n with
  | case1 => rw [packCalls,consume]; rfl
  | case2 i x l r ih =>
    rw [packCalls,consume]
    split
    · simp only [ih,List.length_cons,Nat.add_comm]
    · rfl

def wakeCalls (t : Nat) (b : Pool) :=
  if b.root.due ≤ t then drainCalls b.rest else dueCalls t b.rest

theorem wake_count {b : Pool} (ok : Valid b.rest) (t : Nat) :
    wakeCalls t b + Jump.awaken t b.bank = Jump.released t b.bank := by
  have d := (due_eq t ok).2.1
  simp only [wakeCalls,Jump.awaken,Jump.released,Pool.bank,drain_count,due_count,d]
  by_cases due : b.root.due ≤ t
  · simp [due,Nat.add_comm]
  · by_cases empty : mature t (drain b.rest) = []
    · simp [due,empty]
    · simp [due,empty,Nat.add_comm]

def gatherCalls (t : Nat) : List Pool → Nat
  | [] => 0
  | b::bs => wakeCalls t b + 1 + gatherCalls t bs

theorem gather_count {ps : List Pool} (ok : PoolsValid ps) (t : Nat) :
    gatherCalls t ps + total (Jump.awaken t) (ps.map Pool.bank) =
      ps.length + total (Jump.released t) (ps.map Pool.bank) := by
  induction ps with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [gatherCalls,List.length_cons,List.map_cons,total_cons,total_cons]
    have := wake_count head t
    have := ih tail
    omega

def fuseCalls : List Pool → Nat
  | [] => 0
  | _::ps => 2 + fuseCalls ps

theorem fuse_count (ps : List Pool) : fuseCalls ps = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons b bs ih => rw [fuseCalls,ih,List.length_cons]; omega

def emitCalls (b : Batch) (p : Nat → Nat) (t : Nat) :=
  let r := b.economic.root p t
  if r.mass = 0 then 0 else
    1 + fuseCalls b.idle + packCalls (meld b.pool (fuse b.idle)) r.mass

theorem emit_count {b : Batch} {a : Harvest} {t : Nat} {p : Nat → Nat}
    {tail : List Bank} (agree : Agrees b a) (keys : (a.saved.map lowID).Nodup)
    (low : ∀ c ∈ a.idle, c.root.due ≤ Stack.gate a p t)
    (high : ∀ c ∈ tail, Stack.gate a p t < c.root.due) :
    let r := a.root p t
    emitCalls b p t ≤ 1 + 2*Jump.adoptions r (a.idle ++ tail) +
      Jump.packed r a.pool (a.idle ++ tail) := by
  let r := a.root p t
  have root : b.economic.root p t = r := agree.root p t
  change emitCalls b p t ≤ 1 + 2*Jump.adoptions r (a.idle ++ tail) +
    Jump.packed r a.pool (a.idle ++ tail)
  by_cases free : r.mass = 0
  · simp only [emitCalls,root,if_pos free]
    exact Nat.zero_le _
  · have positive : a.limit p ≠ 0 := free
    have take : takeIn r.due a.idle = a.idle := by
      apply List.filter_eq_self.mpr
      intro c hc
      have bound := low _ hc
      rw [Stack.gate,if_neg positive] at bound
      exact decide_eq_true bound
    have none : takeIn r.due tail = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      have after := high _ hc
      rw [Stack.gate,if_neg positive] at after
      exact fun h => Nat.not_le_of_gt after (of_decide_eq_true h)
    have chosen : takeIn r.due (a.idle ++ tail) = a.idle := by
      unfold takeIn at *
      rw [List.filter_append,take,none,List.append_nil]
    let q := meld b.pool (fuse b.idle)
    have ok : Valid q := meld_ok agree.heap (fuse_ok agree.valid)
    have old : (all (fuse b.idle)).Perm (files a.idle) := by rw [← agree.idle]; exact fuse_all _
    have perm : (all q).Perm a.saved := (meld_perm _ _).trans (agree.pool.append old)
    have rank : drain q = ranked (a.pool ++ files a.idle) := drain_ranked ok perm keys
    have part := (consume_eq ok r.mass).2
    have count : b.idle.length = a.idle.length := by rw [← agree.idle,List.length_map]
    simp only [emitCalls,root,Jump.adoptions,Jump.packed,if_neg free,
      chosen,fuse_count,count,pack_count,← rank,part]
    exact Nat.le_refl _

def updateCalls (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) :=
  gatherCalls t (pass (quiet t) s).1 + emitCalls (select t p fresh s).1 p t

theorem awake_none {t : Nat} {bs : List Bank} (quiet : Scale.Quiet (t+1) bs) :
    total (Jump.awaken t) bs = 0 := by
  have count := (Stack.idle_info t [] bs).2.2
  rw [Stack.empty_prefix quiet] at count
  change bs.length + total (Jump.awaken t) bs = bs.length at count
  omega

theorem first_cost {s : Deck} {t : Nat} (good : Well t s) (p : Nat → Nat) (fresh : IDs) :
    let a := takeAll t fresh (banks s)
    gatherCalls t (pass (quiet t) s).1 ≤
      total (Jump.released t) (banks s) + Jump.adoptions (a.root p t) a.idle := by
  let w := pass (quiet t) s
  have fired := gather_count (pass_safe (quiet t) good.valid).1 t
  obtain ⟨cut,_,sl⟩ := Stack.wake_spec t good.cache
  rw [wake_prefix] at cut sl
  have split : banks s = w.1.map Pool.bank ++ Stack.unpack (erase w.2) := cut
  have wakes : total (Jump.awaken t) (banks s) = total (Jump.awaken t) (w.1.map Pool.bank) := by
    rw [split,total_join,awake_none sl,Nat.add_zero]
  have files : total (Jump.released t) (w.1.map Pool.bank) ≤ total (Jump.released t) (banks s) := by
    rw [split,total_join]
    exact Nat.le_add_right _ _
  let a := takeAll t fresh (banks s)
  have length : w.1.length ≤ (Stack.split t p fresh (erase s)).popped := by
    simp only [Stack.split,wake_prefix,List.length_map]
    exact Nat.le_add_right _ _
  have popped : (Stack.split t p fresh (erase s)).popped =
      total (Jump.awaken t) (banks s) + Jump.adoptions (a.root p t) a.idle :=
    (Stack.pop_count good.cache good.order p fresh).1
  change gatherCalls t w.1 + total (Jump.awaken t) (w.1.map Pool.bank) =
    w.1.length + total (Jump.released t) (w.1.map Pool.bank) at fired
  change gatherCalls t w.1 ≤ total (Jump.released t) (banks s) + Jump.adoptions (a.root p t) a.idle
  omega

theorem event_cost {s : Deck} {t : Nat} {fresh : IDs} (good : Well t s)
    (clean : Ready fresh (banks s)) (p : Nat → Nat) :
    updateCalls t p fresh s ≤
      1 + Jump.touches t p fresh (banks s) + 2*Jump.changes t p fresh (banks s) := by
  let z := Stack.split t p fresh (erase s)
  let v := select t p fresh s
  let a := takeAll t fresh (banks s)
  have parts : Stack.SplitOK t p fresh (erase s) z := Stack.split_ok good.cache good.order p fresh
  have exactH : a = Stack.extend z.h (Stack.unpack z.kept) := parts.full
  have keys : (z.h.saved.map lowID).Nodup :=
    unique_short (exactH ▸ (show (a.saved.map lowID).Nodup from unique_harvest clean))
  have charge : emitCalls v.1 p t ≤ 1 + 2*Jump.adoptions (a.root p t) a.idle +
      Jump.packed (a.root p t) a.pool a.idle := by
    have matchA : Agrees v.1 z.h := (select_eq good.valid t p fresh).1
    have eb := emit_count (b:=v.1) (a:=z.h) (t:=t) (p:=p) (tail:=Stack.unpack z.kept)
      matchA keys parts.low parts.high
    rw [exactH]
    exact eb
  have start : gatherCalls t (pass (quiet t) s).1 ≤
    total (Jump.released t) (banks s) + Jump.adoptions (a.root p t) a.idle := first_cost good p fresh
  unfold Jump.touches Jump.changes Jump.transfers Jump.sources
  change gatherCalls t (pass (quiet t) s).1 + emitCalls v.1 p t ≤ _
  dsimp only
  unfold a at charge start
  omega

#print axioms gather_count
#print axioms emit_count
#print axioms event_cost
end Ticket.Machine.Leftist.Cost

