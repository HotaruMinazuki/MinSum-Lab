import TSFraction

namespace Ticket.Threshold.Cursor
open Machine Machine.Raw
open Machine.Raw.Fractional (Fee)

variable {xs ys : List IDs} {w v : Prices} {n q i : Nat}

theorem feed_length (w : Prices) (i : Nat) (c : Live) (xs : List IDs) :
    (feed w i c xs).length=xs.length := by
  induction xs generalizing i c with
  | nil => rfl
  | cons b bs ih => rw [feed,List.length_cons,List.length_cons,ih]

theorem feed_view {j : Nat} (inside : i+j<xs.length) :
    Path.view (feed w i (context xs w i) (xs.drop i)) j =
      (context xs w (i+j+1)).store.frame := by
  induction j generalizing i with
  | zero =>
    have now : i<xs.length := by omega
    rw [List.drop_eq_getElem_cons now,feed,Nat.add_zero,context,Raw.get,List.getElem?_eq_getElem now]
    rfl
  | succ j ih =>
    have now : i<xs.length := by omega
    have next : update i (context xs w i) xs[i] w=context xs w (i+1) := by
      rw [context,Raw.get,List.getElem?_eq_getElem now]
      rfl
    rw [List.drop_eq_getElem_cons now,feed,Path.view_succ,next,
      show i+j.succ=i+1+j by omega]
    exact ih (by omega)

theorem context_frame (nz : 0<q) (u : valid xs) (le : i≤xs.length) (fits : Fits xs w q) :
    (context xs w i).store.frame=(point xs (units w q) q i).frame := by
  let d := denominator (xs.take i) w
  have dvd : d ∣ q := denom_min (fits.cut i)
  have eq := upgrade (denom_pos _ _) nz dvd u le (denom_ok _ w)
  rw [context_ok u le,← eq]
  split
  · rfl
  · exact (Dilate.frame_store _ _).symm

theorem stream_eq (nz : 0<q) (u : valid xs) (fits : Fits xs w q) :
    stream xs w = online xs (units w q) q := by
  have len : (stream xs w).length=xs.length := feed_length _ _ _ _
  have endLen : (online xs (units w q) q).length=xs.length := Path.sample_length _ _ _ _
  apply List.ext_getElem (len.trans endLen.symm)
  intro j hj hk
  have inside : j<xs.length := by omega
  have seen := feed_view (i:=0) (j:=j) (w:=w) (xs:=xs) (by omega)
  rw [List.drop_zero,Nat.zero_add] at seen
  rw [← Path.view_get hj,← Path.view_get hk]
  exact seen.trans ((context_frame nz u inside fits).trans (point_view nz inside))

theorem three_at (nz : 0<q) (u : valid xs) (fits : Fits xs w q) :
    Three xs (units w q) q (stream xs w) := by
  rw [stream_eq nz u fits]
  exact three _ _ _ nz u

theorem stream_three (xs : List IDs) (w : Prices) (u : valid xs) :
    Three xs (units w (denominator xs w)) (denominator xs w) (stream xs w) :=
  three_at (denom_pos _ _) u (denom_ok _ _)

theorem causal (u : valid xs) (r : valid ys) (lh : n≤xs.length) (rh : n≤ys.length)
    (same : xs.take n=ys.take n)
    (seen : ∀ x ∈ (xs.take n).flatten,
      (w x).num*(v x).den=(v x).num*(w x).den) :
    (stream xs w).take n=(stream ys v).take n := by
  rw [stream_eq (denom_pos _ _) u (denom_ok _ _),stream_eq (denom_pos _ _) r (denom_ok _ _)]
  apply rational_causal (denom_pos _ _) (denom_pos _ _) u r lh rh same
  intro x hx
  exact Fee.same ((denom_ok _ _).cut n x hx)
    ((denom_ok _ _).cut n x (by rw [← same]; exact hx)) (seen x hx)

def examplePrice (x : Nat) : Fee :=
  if x=7 then ⟨11,3,by decide⟩ else if x=12 then ⟨9,4,by decide⟩
  else if x=15 then ⟨7,5,by decide⟩ else ⟨0,1,by decide⟩

#eval (List.range (demo.length+1)).map fun i => (context demo examplePrice i).grid
#eval stream demo examplePrice
#eval stream demo examplePrice == online demo (units examplePrice 60) 60

#print axioms context_frame
#print axioms three_at
#print axioms stream_three
#print axioms causal
end Ticket.Threshold.Cursor
