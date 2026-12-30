import TSRescale

namespace Ticket.Threshold.Dilate
open Machine

variable {k : Nat}

def choice (k : Nat) : Decision → Decision
  | .stop => .stop
  | .take x xs => .take (box k x) (xs.map (box k))
  | .park p ps => .park (pool k p) (ps.map (pool k))

theorem pick_map (pos : 0<k) (d : Nat) (xs : List Box) (ps : List Pool) :
    pick (d*k) (xs.map (box k)) (ps.map (pool k))=choice k (pick d xs ps) := by
  simp only [pick,rank_map pos,order_map pos]
  cases rank xs <;> cases order ps <;>
    simp only [List.map_nil,List.map_cons,due,trigger,Nat.mul_lt_mul_right pos,
      Nat.mul_le_mul_right_iff pos] <;> repeat' first | rfl | split

theorem gap_map (k t : Nat) (a : Site) : (state k a).gap (t*k)=a.gap t*k := by
  simp only [Site.gap,state,due,rent_map,Nat.sub_mul]

theorem fuel_map (k : Nat) (a : Site) : (state k a).fuel=a.fuel := by
  simp [Site.fuel,state]

theorem plan_map (pos : 0<k) (t : Nat) (a : Site) (n : Nat) :
    plan (t*k) (state k a) n=result k (plan t a n) := by
  induction n generalizing a with
  | zero =>
    rw [plan,plan,gap_map,finish_map pos]
  | succ n ih =>
    rw [plan,plan,gap_map]
    have eq : pick (a.gap t*k) (state k a).todo (state k a).outer=
        choice k (pick (a.gap t) a.todo a.outer) := pick_map pos _ _ _
    rw [eq]
    cases pick (a.gap t) a.todo a.outer with
    | stop => exact finish_map pos _ _ _
    | park p ps => exact attach_map pos _ _ _ _
    | take x tail =>
      have head : (state k a).base.due=a.base.due*k := rfl
      have fee : rent (t*k) (state k (a.grow t x tail)).locked=
          rent t (a.grow t x tail).locked*k := rent_map _ _ _
      simp only [choice,grow_map pos,head,due,fee,← Nat.add_mul,Nat.mul_le_mul_right_iff pos,
        finish_map pos,ih]
      split <;> rfl

theorem replan_map (pos : 0<k) (t : Nat) (b : Box) (xs : List Box) (ps : List Pool) :
    replan (t*k) (box k b) (xs.map (box k)) (ps.map (pool k))=
      result k (replan t b xs ps) := by
  have eq : site (t*k) (box k b) [] (xs.map (box k)) (ps.map (pool k))=
      state k (site t b [] xs ps) := site_map pos _ _ [] _ _
  simp only [replan,eq,fuel_map,plan_map pos]

theorem born_map (k : Nat) (w : Nat → Nat) (t : Nat) (xs : IDs) :
    bornBox (Scale.price k w) (t*k) xs=box k (bornBox w t xs) := by
  have length : (freshTags (Scale.price k w) (t*k) xs).length=(freshTags w t xs).length*k := by
    simp [freshTags,schedule_length,Scale.sum_scale]
  have groups : freshTags (Scale.price k w) (t*k) xs=(freshTags w t xs).flatMap (tags k) :=
    fresh k w t t xs
  simp only [bornBox,length,← Nat.add_mul]
  rw [groups,mint]
  rfl

theorem next_map (pos : 0<k) (t : Nat) (p : Pool) :
    nextBox (t*k) (pool k p)=box k (nextBox t p) := by
  simp only [nextBox,root,keys,cap,js,renew_log pos,done_log pos,log_length,← Nat.add_mul]
  rfl

theorem add_map (k : Nat) (xs : Log) (z : Out) :
    addMarks (log k xs) (result k z)=result k (addMarks xs z) := by
  simp [addMarks,result]

theorem accept_map (pos : 0<k) (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Pool) :
    accept (Scale.price k w) (t*k) xs (ps.map (pool k))=result k (accept w t xs ps) := by
  unfold accept
  split
  · rfl
  · have eq : ∀ b, replan (t*k) (box k b) [] (ps.map (pool k))=
          result k (replan t b [] ps) := fun b => replan_map pos t b [] ps
    simp only [born_map,js,eq,add_map]

theorem dispatch_map (pos : 0<k) (t : Nat) (p : Pool) (ps : List Pool) :
    dispatch (t*k) (pool k p) (ps.map (pool k))=result k (dispatch t p ps) := by
  simp only [dispatch,cap,root,js,rest,next_map pos,issue_log pos,replan_map pos,add_map]

theorem wake_map (pos : 0<k) (t : Nat) (ps : List Pool) :
    wake (t*k) (ps.map (pool k))=result k (wake t ps) := by
  simp only [wake,order_map pos]
  cases order ps with
  | nil => rfl
  | cons p ps =>
    simp only [List.map_cons,trigger,unscale pos,dispatch_map pos,apply_ite]
    split <;> rfl

theorem execute_map (pos : 0<k) (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Pool) :
    execute (Scale.price k w) (t*k) xs (ps.map (pool k))=result k (execute w t xs ps) := by
  have out : ∀ z, (result k z).pools=z.pools.map (pool k) := fun _ => rfl
  have marks : ∀ z, (result k z).marks=log k z.marks := fun _ => rfl
  simp only [execute,combine,accept_map pos,out,marks,wake_map pos,add_map]

#print axioms pick_map
#print axioms plan_map
#print axioms execute_map
end Ticket.Threshold.Dilate
