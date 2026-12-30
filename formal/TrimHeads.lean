import TrimPhysical
import CurrentCausal

/-! Only one current key directory and a current price table. Prices
for stale IDs are implicitly one grid unit. Old virtual file membership
and service spans still exist, so this is not a bound on total state. -/
namespace Ticket.Threshold.Heads
open Machine Machine.Raw Dyadic Changing LSM

structure State where
  count : Nat
  dir : Current.Directory
  cache : Cached.Cache
  pools : List Runs.Bucket
  files : List Descriptor.File

def begin : State := ⟨0,∅,Cached.initial,[],[]⟩

def width (i n : Nat) := 2 ^ ((10*(n+1)*(i+1)*(i+2)).log2+1)

def fresh (dir : Current.Directory) (c : Cached.Cache) (i n : Nat) (row : Nat → Nat) :
    Cached.Cache :=
  let d := width i n
  ⟨d,Nat.pow_pos (by decide),Cached.fill (Current.ids dir) (Cached.restrict c d row) ∅⟩

def amount (a : Cached.Cache) (x : Nat) := a.prices[x]?.getD 1

def respond (dir : Current.Directory) (i : Nat) (s : State) (b : IDs) (row : Nat → Nat) :=
  let n := s.count+b.length
  let cache := fresh dir s.cache i n row
  let prev := if i=0 then cache.width else s.cache.width
  let ps := Pieces.move prev cache.width i (amount cache) s.pools b
  let todo := Current.plan cache.prices s.files b (Pieces.view ps)
  (todo.2,(⟨n,dir,cache,ps,todo.1⟩ : State))

def step (k : Schema) (i : Nat) (s : State) (b : IDs) (row : Nat → Nat) :=
  respond (Current.update k s.dir b) i s b row

def feed (k : Schema) (obs : Answers) (i : Nat) (s : State) : List IDs → List Descriptor.Action
  | [] => []
  | b::bs =>
    let act := step k i s b (obs i)
    act.1 :: feed k obs (i+1) act.2 bs

def run (k : Schema) (xs : List IDs) (obs : Answers) := feed k obs 0 begin xs

variable {xs : List IDs} {k : Schema} {i : Nat} {obs : Answers} {s : State}

theorem fresh_eq (dir : Current.Directory) (c : Cached.Cache) (i : Nat) (us : IDs)
    (row : Nat → Nat) : fresh dir c i us.length row=Current.refresh dir c i us row := rfl

theorem amount_eq {small full : Cached.Cache}
    (ok : Current.Compact k (arrived xs i) small full)
    (ready : Cached.Ready xs (masked k xs obs) full (i+1)) :
    amount small=Dyadic.clip xs (masked k xs obs) i := by
  rw [Cached.Ready] at ready
  funext x
  rw [amount,ok.exact,ready.2]
  by_cases yes : x∈arrived xs i ∧ Fresh k (arrived xs i) x
  · simp [yes.1,yes.2]
  · have pos := clip_positive xs (masked k xs obs) i x
    have hi := clipped xs (masked k xs obs) i x
    have no : masked k xs obs i x=0 := by rw [masked,if_neg yes]
    rw [no] at hi
    have one : Dyadic.clip xs (masked k xs obs) i x = 1 := by omega
    rw [one]
    split <;> first | rfl | split <;> rfl

structure Sync (k : Schema) (xs : List IDs) (obs : Answers) (i : Nat) (s : State) : Prop where
  size : s.count = (xs.take i).flatten.length
  dir : Current.Valid k (xs.take i).flatten s.dir
  cache : ∃ full, Current.Compact k (xs.take i).flatten s.cache full ∧
    Cached.Ready xs (masked k xs obs) full i
  pools : s.pools = Pieces.ctx xs (masked k xs obs) i
  files : Current.Inside s.files (xs.take i).flatten

theorem start (k : Schema) (xs : List IDs) (obs : Answers) : Sync k xs obs 0 begin :=
  ⟨rfl,Current.empty k,⟨_,Current.initial k,Cached.ready_initial _ _⟩,rfl,by intro d hd; contradiction⟩

theorem previous (good : Sync k xs obs i s) :
    (if i=0 then den xs i else s.cache.width)=den xs (i-1) := by
  obtain ⟨full,ok,ready⟩ := good.cache
  cases i with
  | zero => rfl
  | succ i =>
    rw [Cached.Ready] at ready
    exact ok.width.trans ready.1

theorem visible (u : valid xs) (obs : Answers) (hi : i<xs.length) :
    ∀ H ∈ Pieces.view (Pieces.ctx xs obs (i+1)), H ⊆ arrived xs i := by
  have legal := meter_covers u obs
  have validStep : i<(meter xs obs).length := by rw [← legal.1]; exact hi
  rw [Pieces.view_eq obs u hi,Path.view_get validStep]
  exact fun H hh x hx => ((legal.2 i validStep).2.2 x).mpr ⟨H,hh,hx⟩

#print axioms amount_eq
#print axioms visible
end Ticket.Threshold.Heads
