import HeapPool

/-! Heap-backed stack. The two passes test only cached minima and root
deadlines. Projection to the existing stack is a proof relation. -/
namespace Ticket.Machine.Leftist

structure Cell where
  pool : Pool
  first : Nat
deriving Repr

abbrev Deck := List Cell

def Cell.erase (e : Cell) : Stack.Entry := ⟨e.pool.bank,e.first⟩
def erase (s : Deck) := s.map Cell.erase
def banks (s : Deck) := Stack.unpack (erase s)

def Safe (s : Deck) := ∀ e ∈ s, Valid e.pool.rest

def push (b : Pool) (s : Deck) : Deck :=
  let due := first b.root.due b.rest
  let mark := match s with
    | [] => due
    | h::_ => min due h.first
  ⟨b,mark⟩::s

def prepend : List Pool → Deck → Deck
  | [],s => s
  | b::bs,s => push b (prepend bs s)

theorem erase_cons (e : Cell) (s : Deck) : erase (e::s) = e.erase::erase s := rfl

theorem push_safe {b : Pool} {s : Deck} (good : Valid b.rest) (ok : Safe s) :
    Safe (push b s) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|mem
  · exact good
  · exact ok e mem

theorem push_eq {b : Pool} (ok : Valid b.rest) (s : Deck) :
    erase (push b s) = Stack.push b.bank (erase s) := by
  cases s <;> simp [erase,push,Stack.push,Cell.erase,Pool.bank,Stack.wakeTime,first_eq ok]

theorem prepend_safe {ps : List Pool} {s : Deck} (good : PoolsValid ps) (ok : Safe s) :
    Safe (prepend ps s) := by
  induction ps with
  | nil => exact ok
  | cons b bs ih =>
    obtain ⟨h,v⟩ := List.forall_mem_cons.mp good
    exact push_safe h (ih v)

theorem prepend_eq {ps : List Pool} (good : PoolsValid ps) (s : Deck) :
    erase (prepend ps s) = Stack.prepend (ps.map Pool.bank) (erase s) := by
  induction ps with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h,v⟩ := List.forall_mem_cons.mp good
    rw [prepend,push_eq h,ih v,List.map_cons,Stack.prepend]

def pass (stop : Cell → Bool) : Deck → List Pool × Deck
  | [] => ([],[])
  | h::s =>
    if stop h then ([],h::s) else
      let a := pass stop s
      (h.pool::a.1,a.2)

theorem pass_safe (stop : Cell → Bool) {s : Deck} (ok : Safe s) :
    PoolsValid (pass stop s).1 ∧ Safe (pass stop s).2 := by
  induction s with
  | nil => exact ⟨by intro a h; contradiction,ok⟩
  | cons e s ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨front,kept⟩ := ih tail
    rw [pass]
    split
    · exact ⟨by intro a h; contradiction,ok⟩
    · exact ⟨List.forall_mem_cons.mpr ⟨head,front⟩,kept⟩

def quiet (t : Nat) (e : Cell) := decide (t < e.first)
def outside (d : Nat) (e : Cell) := decide (d < e.pool.root.due)

theorem wake_prefix (t : Nat) (s : Deck) :
    Stack.wakePrefix t (erase s) =
      ((pass (quiet t) s).1.map Pool.bank,erase (pass (quiet t) s).2) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [erase_cons,Stack.wakePrefix,pass,ih]
    by_cases sl : t < e.first <;> simp [Cell.erase,quiet,sl,erase_cons]

theorem adopt_prefix (d : Nat) (s : Deck) :
    Stack.adoptPrefix d (erase s) =
      ((pass (outside d) s).1.map Pool.bank,erase (pass (outside d) s).2) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [erase_cons,Stack.adoptPrefix,pass,ih]
    by_cases later : d < e.pool.root.due
    · simp [outside,later,Cell.erase,Pool.bank,Nat.not_le_of_gt later,erase_cons]
    · simp [outside,later,Cell.erase,Pool.bank,Nat.le_of_not_gt later,erase_cons]

def select (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) : Batch × Deck :=
  let firstPass := pass (quiet t) s
  let a := gather t fresh firstPass.1
  let second := pass (outside (Stack.gate a.economic p t)) firstPass.2
  ({a with idle := a.idle ++ second.1},second.2)

def update (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) : Deck :=
  let h := select t p fresh s
  prepend (emit h.1 p t) h.2

theorem select_eq {s : Deck} (ok : Safe s) (t : Nat) (p : Nat → Nat) (fresh : IDs) :
    let z := Stack.split t p fresh (erase s)
    let h := select t p fresh s
    Agrees h.1 z.h ∧ erase h.2 = z.kept ∧ Safe h.2 := by
  obtain ⟨head,tail⟩ := pass_safe (quiet t) ok
  have agree := gather_eq t fresh head
  obtain ⟨selected,kept⟩ := pass_safe
    (outside (Stack.gate (gather t fresh (pass (quiet t) s).1).economic p t)) tail
  simp only [Stack.split,wake_prefix,← agree.gate,adopt_prefix,select]
  exact ⟨agree.extend selected,trivial,kept⟩

structure Well (t : Nat) (s : Deck) : Prop where
  valid : Safe s
  cache : Stack.Cached (erase s)
  order : Stack.Ordered t (banks s)

theorem update_eq {s : Deck} {t : Nat} {fresh : IDs} (good : Well t s)
    (ready : Ready fresh (banks s)) (p : Nat → Nat) :
    erase (update t p fresh s) = Stack.update t p fresh (erase s) ∧
      Well (t+1) (update t p fresh s) := by
  let z := Stack.split t p fresh (erase s)
  let h := select t p fresh s
  have checked : Stack.SplitOK t p fresh (erase s) z := Stack.split_ok good.cache good.order p fresh
  obtain ⟨matchEvent,keep,tail⟩ := select_eq good.valid t p fresh
  have matchA : Agrees h.1 z.h := matchEvent
  have keys : (z.h.saved.map lowID).Nodup := by
    have all : ((takeAll t fresh (Stack.unpack (erase s))).saved.map lowID).Nodup :=
      unique_harvest ready
    rw [checked.full] at all
    exact unique_short all
  have sl : Scale.Quiet (t+1) z.h.idle := by
    have parts := (Stack.idle_info t fresh (Stack.unpack (erase s))).2.1
    rw [checked.full] at parts
    exact fun b hb => parts _ (List.mem_append_left _ hb)
  have built := emit_valid matchA p t
  have exactStep : erase (update t p fresh s) = Stack.update t p fresh (erase s) := by
    change erase (prepend (emit h.1 p t) h.2) = Stack.prepend (z.h.output p t) z.kept
    rw [prepend_eq built,emit_eq matchA keys sl checked.low]
    exact congrArg _ keep
  obtain ⟨stored,ord⟩ := Stack.update_ok good.cache good.order p fresh
  refine ⟨exactStep,prepend_safe built tail,?_,?_⟩
  · rw [exactStep]; exact stored
  · rw [banks,exactStep]; exact ord

#print axioms select_eq
#print axioms update_eq
end Ticket.Machine.Leftist

