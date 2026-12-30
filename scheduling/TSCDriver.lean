import TSCZero

namespace Ticket.Threshold.Runs
open Machine Machine.Raw
open Machine.Raw.Fractional (Fee common)
open Cursor (Prices units denominator)

def nextTime (t last : Nat) (ps : List Bucket) :=
  match rankBuckets ps with
  | [] => last
  | p::_ => min last (max t p.wake)

def jump (last t : Nat) (s : Index) : Nat → Index
  | 0 => s
  | n+1 =>
    let j := nextTime t last s.pools
    if j<last then jump last (j+1) (tick (fun _ => 0) j [] s) n
    else s

def query (w : Nat → Nat) (i q : Nat) (b : IDs) (s : Index) :=
  let u := tick w (i*q) b s
  jump ((i+1)*q) (i*q+1) u (q-1)

structure Current where
  grid : Nat
  index : Index
deriving Repr

def Current.unpack (c : Current) : Cursor.Live := ⟨c.grid,c.index.unpack⟩
def Current.frame (c : Current) := c.index.frame

def begin : Current := ⟨1,⟨[],[]⟩⟩

def update (i : Nat) (c : Current) (batch : IDs) (w : Prices) : Current :=
  let q := Nat.lcm c.grid (common (batch.map w))
  let s := if q=c.grid then c.index else c.index.grow (q/c.grid)
  ⟨q,query (units w q) i q batch s⟩

def feed (w : Prices) (i : Nat) (c : Current) : List IDs → List Path.Frame
  | [] => []
  | b::bs =>
    let u := update i c b w
    u.frame :: feed w (i+1) u bs

def stream (xs : List IDs) (w : Prices) := feed w 0 begin xs

theorem next_map (t last : Nat) (ps : List Bucket) :
    Cursor.target t last (ps.map Bucket.unpack)=nextTime t last ps := by
  rw [Cursor.target,nextTime,order_map]
  cases rankBuckets ps <;> rfl

theorem jump_map (last t : Nat) (s : Index) (n : Nat) :
    Cursor.rush last t s.unpack n=(jump last t s n).unpack := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have eq : Cursor.target t last s.unpack.pools=nextTime t last s.pools := next_map _ _ _
    simp only [Cursor.rush,jump,eq,tick_map,ih]
    split <;> rfl

theorem query_map (w : Nat → Nat) (i q : Nat) (b : IDs) (s : Index) :
    Cursor.step w i q b s.unpack=(query w i q b s).unpack := by
  simp only [Cursor.step,query,tick_map,jump_map]

theorem update_map (i : Nat) (c : Current) (b : IDs) (w : Prices) :
    Cursor.update i c.unpack b w=(update i c b w).unpack := by
  simp only [Cursor.update,update,Current.unpack]
  split <;> simp only [grow_index,← query_map]

theorem feed_map (w : Prices) (i : Nat) (c : Current) (xs : List IDs) :
    feed w i c xs=Cursor.feed w i c.unpack xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons x xs ih =>
    rw [feed,Cursor.feed,update_map,ih]
    simp only [Current.frame,Current.unpack,frame_map]

theorem stream_map (xs : List IDs) (w : Prices) : stream xs w=Cursor.stream xs w :=
  feed_map w 0 begin xs

theorem three_at {xs : List IDs} {w : Prices} {q : Nat}
    (nz : 0<q) (u : valid xs) (fits : Cursor.Fits xs w q) :
    Three xs (units w q) q (stream xs w) := by
  rw [stream_map]
  exact Cursor.three_at nz u fits

theorem stream_three (xs : List IDs) (w : Prices) (u : valid xs) :
    Three xs (units w (denominator xs w)) (denominator xs w) (stream xs w) := by
  rw [stream_map]
  exact Cursor.stream_three xs w u

theorem causal {xs ys : List IDs} {w v : Prices} {n : Nat} (u : valid xs) (r : valid ys)
    (lh : n≤xs.length) (rh : n≤ys.length) (same : xs.take n=ys.take n)
    (seen : ∀ x ∈ (xs.take n).flatten,
      (w x).num*(v x).den=(v x).num*(w x).den) :
    (stream xs w).take n=(stream ys v).take n := by
  rw [stream_map,stream_map]
  exact Cursor.causal u r lh rh same seen

#eval stream demo Cursor.examplePrice == Cursor.stream demo Cursor.examplePrice

#print axioms jump_map
#print axioms query_map
#print axioms update_map
#print axioms stream_three
#print axioms causal
end Ticket.Threshold.Runs
