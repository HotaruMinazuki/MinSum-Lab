import WholeRepresentative

/-! Input cost for descriptor-directed compaction. A descriptor can
select files which have become entirely stale. Even this more inclusive
scan policy spends at most the retirement allowance. -/
namespace Ticket.Machine.Retirement
open LSM.Surface

def routeWork (k : LSM.Schema) (A B V : Path.Frame) (old : Balance) :=
  ((Path.New A B).map (fun g => ((group k A (shadowOf k V g)).map old).sum)).sum

def routeFrom (k : LSM.Schema) (vs : List Path.Frame) (fee : Tariff) (i : Nat)
    (prev : Path.Frame) (old : Balance) : List Path.Frame → Nat
  | [] => 0
  | c::cs => routeWork k prev c (Path.view vs i) old +
      routeFrom k vs fee (i+1) c (update fee i prev c old) cs

def representative (k : LSM.Schema) (vs : List Path.Frame) (fee : Tariff)
    (cs : List Path.Frame) := routeFrom k vs fee 0 [] initial cs

theorem route_row {k : LSM.Schema} {u fresh : IDs} {A B V : Path.Frame}
    (ok : Grouping k u A fresh B V) (old : Balance) {f : IDs} (hf : f ∈ A) :
    ((Path.New A B).map (fun g => if picked (payload k f) (shadowOf k V g)
      then old f else 0)).sum ≤ if ¬Path.Seen f B then old f else 0 := by
  by_cases any : ∃ g ∈ Path.New A B, picked (payload k f) (shadowOf k V g) = true
  · obtain ⟨g,hg,hit⟩ := any
    have used : f ∈ group k A (shadowOf k V g) := List.mem_filter.mpr ⟨hf,hit⟩
    obtain ⟨hG,lg⟩ := ok.shadow (Path.mem_new.mp hg).1
    have out := (Path.mem_new.mp (Grouping.retiring hg lg used)).2
    rw [if_pos out]
    have inside : Path.Seen g (Path.New A B) := ⟨g,hg,Path.Same.refl _⟩
    have unique : Path.Unique (Path.New A B) := List.Pairwise.filter _ ok.valid
    have total := Path.row_total g _ (old f) unique
    rw [if_pos inside] at total
    apply Nat.le_trans _ (Nat.le_of_eq total)
    apply Machine.total_mono
    intro h hh
    by_cases both : picked (payload k f) (shadowOf k V h) = true
    · obtain ⟨hH,lh⟩ := ok.shadow (Path.mem_new.mp hh).1
      have same := ok.exclusive (Path.mem_new.mp hg).1 hG hH lg lh hit both
      have sem : Path.Same g h := by rw [same]; exact Path.Same.refl _
      simp only [if_pos both,if_pos sem,Nat.le_refl]
    · simp [both]
  · apply Nat.le_trans (Nat.le_of_eq (Path.sum_zero _ _ ?_)) (Nat.zero_le _)
    intro g hg
    exact if_neg (fun hit => any ⟨g,hg,hit⟩)

theorem route_work_le {k : LSM.Schema} {u fresh : IDs} {A B V : Path.Frame}
    (ok : Grouping k u A fresh B V) (old : Balance) :
    routeWork k A B V old ≤ ((Path.New B A).map old).sum := by
  have transpose := Path.exchange (Path.New A B) A
    (fun g f => if picked (payload k f) (shadowOf k V g) then old f else 0)
  have start : routeWork k A B V old =
      ((Path.New A B).map (fun g => (A.map (fun f =>
        if picked (payload k f) (shadowOf k V g) then old f else 0)).sum)).sum := by
    apply Path.sum_same
    intro g _
    exact filter_price A _ old
  rw [start,transpose,show Path.New B A = A.filter (fun f => decide (¬Path.Seen f B)) by rfl,
    filter_price]
  simp only [decide_eq_true_eq]
  exact Machine.total_mono (fun _ hf => route_row ok old hf)

theorem route_from_le {k : LSM.Schema} {prev : Path.Frame}
    {cs vs : List Path.Frame} (fee : Tariff) (i : Nat) (old : Balance)
    (events : ∀ j, j < cs.length → ∃ u fresh, Grouping k u (Path.view (prev::cs) j)
      fresh (Path.view cs j) (Path.view vs (i+j))) :
    routeFrom k vs fee i prev old cs ≤ inputFrom fee i prev old cs := by
  induction cs generalizing prev i old with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    obtain ⟨_,_,ok⟩ := events 0 (Nat.zero_lt_succ _)
    rw [routeFrom,inputFrom]
    apply Nat.add_le_add (route_work_le ok old)
    apply ih
    intro j hj
    rw [show i+1+j = i+(j+1) by omega]
    simpa only [Path.view_succ] using events (j+1) (Nat.succ_lt_succ hj)

theorem representative_le {k : LSM.Schema} {xs : List IDs} {vs cs : List Path.Frame}
    (aligned : Aligned k xs vs cs) (ord : LSM.Ordered k xs) (fee : Tariff) :
    representative k vs fee cs ≤ input fee cs := by
  apply route_from_le
  intro i hi
  rw [state_view,Nat.zero_add]
  exact ⟨_,_,aligned.grouping ord (by rw [aligned.route.legal.1]; exact hi)⟩

theorem representative_writes {k : LSM.Schema} {xs : List IDs} {vs cs : List Path.Frame}
    (aligned : Aligned k xs vs cs) (ord : LSM.Ordered k xs) (fee : Tariff) :
    representative k vs fee cs ≤ writesFrom fee 0 [] cs :=
  Nat.le_trans (representative_le aligned ord fee) (input_le aligned.route.legal fee)

#print axioms route_row
#print axioms route_work_le
#print axioms route_from_le
#print axioms representative_le
#print axioms representative_writes
end Ticket.Machine.Retirement
