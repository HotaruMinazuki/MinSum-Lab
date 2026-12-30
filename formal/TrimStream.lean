import TrimLift

namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Dyadic Changing Runs

def move (q d i : Nat) (w : Nat → Nat) (ps : List Bucket) (b : IDs) : List Bucket :=
  let grown := ps.map (Bucket.grow (d/q))
  (Runs.query w i d b ⟨compact w grown,[]⟩).pools

def step (xs : List IDs) (obs : Answers) (i : Nat) :=
  move (den xs (i-1)) (den xs i) i (Dyadic.clip xs obs i)

def ctx (xs : List IDs) (obs : Answers) : Nat → List Bucket
  | 0 => []
  | i+1 => step xs obs i (ctx xs obs i) (Raw.get xs i)

def view (ps : List Bucket) := (⟨ps,[]⟩ : Runs.Index).frame

def feed (xs : List IDs) (obs : Answers) (i : Nat) (ps : List Bucket) :
    List IDs → List Path.Frame
  | [] => []
  | b::bs =>
    let current := step xs obs i ps b
    view current :: feed xs obs (i+1) current bs

def stream (xs : List IDs) (obs : Answers) := feed xs obs 0 [] xs

variable {xs : List IDs} {obs : Answers} {i j : Nat}

theorem ctx_unpack (obs : Answers) (u : valid xs) (len : i≤xs.length) :
    (ctx xs obs i).map Bucket.unpack=atGrid xs obs (den xs (i-1)) i := by
  induction i with
  | zero => simp [ctx,atGrid,boundary,hold]
  | succ i ih =>
    have hi : i<xs.length := len
    have lift := lift_grid obs u (Nat.le_of_lt hi) (den_pos xs (i-1)) (den_pos xs i)
      (divisible xs (by omega)) (fun j hj => divisible xs (by omega))
    let grown := (ctx xs obs i).map (Bucket.grow (den xs i / den xs (i-1)))
    have grown_eq : grown.map Bucket.unpack=atGrid xs obs (den xs i) i := by
      rw [← lift,← ih (by omega)]
      simp only [grown,List.map_map,Function.comp_def,grow_bucket]
    let w := Dyadic.clip xs obs i
    have eq := query_map w i (den xs i) (Raw.get xs i) ⟨compact w grown,[]⟩
    have g := grid_step obs u hi
    rw [Index.unpack,compact_eq,grown_eq] at eq
    exact congrArg Store.pools (eq.symm.trans g)

theorem view_eq (obs : Answers) (u : valid xs) (inside : i<xs.length) :
    view (ctx xs obs (i+1))=Path.view (meter xs obs) i := by
  have lift := lift_grid obs u (show i+1≤xs.length from inside) (den_pos xs (i+1-1))
    (den_pos xs xs.length) (divisible xs (by omega)) (fun j hj => divisible xs (by omega))
  rw [view,← frame_map,Index.unpack,ctx_unpack obs u inside]
  rw [meter,← boundary_view (den_pos xs xs.length) inside]
  change _ = output (fs (atGrid xs obs (den xs xs.length) (i+1)))
  rw [← lift]
  exact (Dilate.frame_store _ ⟨_,[]⟩).symm

theorem feed_length (xs : List IDs) (obs : Answers) (i : Nat) (ps : List Bucket)
    (bs : List IDs) : (feed xs obs i ps bs).length=bs.length := by
  induction bs generalizing i ps with
  | nil => rfl
  | cons b bs ih => rw [feed,List.length_cons,List.length_cons,ih]

theorem feed_view (inside : i+j<xs.length) :
    Path.view (feed xs obs i (ctx xs obs i) (xs.drop i)) j =
      view (ctx xs obs (i+j+1)) := by
  induction j generalizing i with
  | zero =>
    have now : i<xs.length := by omega
    rw [List.drop_eq_getElem_cons now,feed,Nat.add_zero,ctx,Raw.get,List.getElem?_eq_getElem now]
    rfl
  | succ j ih =>
    have now : i<xs.length := by omega
    have next : step xs obs i (ctx xs obs i) xs[i]=ctx xs obs (i+1) := by
      rw [ctx,Raw.get,List.getElem?_eq_getElem now]
      rfl
    rw [List.drop_eq_getElem_cons now,feed,Path.view_succ,next,
      show i+j.succ=i+1+j by omega]
    exact ih (by omega)

theorem stream_eq (u : valid xs) (obs : Answers) : stream xs obs = meter xs obs := by
  have len : (stream xs obs).length=xs.length := feed_length _ _ _ _ _
  have endLen : (meter xs obs).length=xs.length := Path.sample_length _ _ _ _
  apply List.ext_getElem (len.trans endLen.symm)
  intro j hj hk
  have inside : j<xs.length := by omega
  have seen := feed_view (i:=0) (j:=j) (obs:=obs) (xs:=xs) (by omega)
  rw [List.drop_zero,Nat.zero_add] at seen
  rw [← Path.view_get hj,← Path.view_get hk]
  exact seen.trans (view_eq obs u inside)

#print axioms ctx_unpack
#print axioms view_eq
#print axioms stream_eq
end Ticket.Threshold.Pieces
