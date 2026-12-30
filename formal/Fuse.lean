import Margin

/-!
Compress simultaneous comparator columns. Keeping their union for the
longest lifetime preserves coverage and cannot increase additive cost.
The rounding allowance is paid only once per version and start time,
even if the original comparator has exponentially many overlapping files.
-/
namespace Ticket.Fuse
open Machine Machine.Raw

def lastTick (lo : Nat) : List Column → Nat
  | [] => lo
  | c::cs => max c.hi (lastTick lo cs)

def joined (u : IDs) (lo : Nat) (cs : List Column) : Column :=
  ⟨lo,lastTick lo cs,u.filter (fun x => decide (x ∈ cs.flatMap Column.versions))⟩

def bundle (u : IDs) (lo : Nat) (cs : List Column) : List Column :=
  match cs with
  | [] => []
  | _::_ => [joined u lo cs]

theorem longest {c : Column} {cs : List Column} (lo : Nat) (hc : c ∈ cs) :
    c.hi ≤ lastTick lo cs := by
  induction cs with
  | nil => contradiction
  | cons d ds ih =>
    rw [lastTick]
    rcases List.mem_cons.mp hc with rfl|mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

theorem cap {m : Model} {lo : Nat} {cs : List Column}
    (le : lo ≤ m.horizon) (ok : ∀ c ∈ cs, Available m c) :
    lastTick lo cs ≤ m.horizon := by
  induction cs with
  | nil => exact le
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := List.forall_mem_cons.mp ok
    rw [lastTick]
    exact Nat.max_le.mpr ⟨hd.2.1,ih hs⟩

theorem contains {u : IDs} {lo : Nat} {cs : List Column} {x : Nat} :
    x ∈ (joined u lo cs).versions ↔ x ∈ u ∧ x ∈ cs.flatMap Column.versions := by
  simp [joined]

theorem data_total (cs : List Column) (p : Nat → Nat) :
    total p (cs.flatMap Column.versions) = total (fun c => total p c.versions) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons,total_join,ih,total_cons]

theorem base_cost {m : Model} {cs : List Column} {lo : Nat}
    (same : ∀ c ∈ cs, c.lo = lo) :
    total (m.price lo) (cs.flatMap Column.versions) + (lastTick lo cs - lo) ≤ cost m cs := by
  induction cs with
  | nil => simp [lastTick,cost]
  | cons c cs ih =>
    obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp same
    have rest := ih tail
    have here : c.cost m = total (m.price lo) c.versions + (c.hi-lo) := by
      rw [Column.cost,eq]
      rfl
    change _ ≤ c.cost m + cost m cs
    rw [List.flatMap_cons,total_join,lastTick,here]
    omega

theorem const_total (n : Nat) (xs : IDs) : total (fun _ => n) xs = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem bump {u v : IDs} {p r : Nat → Nat} {e : Nat} (nd : u.Nodup)
    (step : ∀ x ∈ u, p x ≤ r x+e) :
    total p (u.filter (fun x => decide (x ∈ v))) ≤ total r v + u.length*e := by
  let f := u.filter (fun x => decide (x ∈ v))
  have mem : ∀ x ∈ f, x ∈ u ∧ x ∈ v := by simp [f]
  have charge : total r f ≤ total r v :=
    LSM.support (List.Pairwise.filter _ nd) (fun x hx _ => ⟨(mem x hx).2,Nat.le_refl _⟩)
  have le : f.length ≤ u.length := List.length_filter_le _ _
  calc
    _ ≤ total (fun x => r x + e) f := total_mono (fun x hx => step x (mem x hx).1)
    _ = total r f + total (fun _ => e) f := Path.sum_add _ _ _
    _ ≤ _ := by rw [const_total]; exact Nat.add_le_add charge (Nat.mul_le_mul_right _ le)

def Refines (cs ds : List Column) :=
  ∀ c ∈ cs, ∀ x t, Covers c x t → ∃ d ∈ ds, Covers d x t

theorem coalesce {m r : Model} {cs : List Column} {u : IDs} {lo e : Nat}
    (nd : u.Nodup) (here : ∀ x, x ∈ u ↔ m.born x ≤ lo)
    (same : ∀ c ∈ cs, c.lo = lo) (ok : ∀ c ∈ cs, Available m c)
    (step : ∀ x ∈ u, m.price lo x ≤ r.price lo x + e) :
    (∀ d ∈ bundle u lo cs, Available m d) ∧ Refines cs (bundle u lo cs) ∧
    cost m (bundle u lo cs) ≤ cost r cs + u.length*e := by
  by_cases nil : cs = []
  · subst cs
    simp [Refines,bundle,cost]
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nil
  have aa := ok a ha
  have lt : lo < a.hi := by rw [← same a ha]; exact aa.1
  have le := Nat.le_trans (Nat.le_of_lt lt) aa.2.1
  have sing : bundle u lo cs = [joined u lo cs] := by
    cases cs with
    | nil => contradiction
    | cons => rfl
  rw [sing]
  refine ⟨?_,?_,?_⟩
  · intro d hd
    have eq := List.eq_of_mem_singleton hd
    subst d
    exact ⟨Nat.lt_of_lt_of_le lt (longest lo ha),cap le ok,
      fun x hx => (here x).mp (contains.mp hx).1⟩
  · intro c hc x t hits
    obtain ⟨mem,start,finish⟩ := hits
    have left : lo ≤ t := by rwa [← same c hc]
    have known : x ∈ u := (here x).mpr (by rw [← same c hc]; exact (ok c hc).2.2 x mem)
    exact ⟨_,List.mem_cons_self,contains.mpr ⟨known,List.mem_flatMap.mpr ⟨c,hc,mem⟩⟩,
      left,Nat.lt_of_lt_of_le finish (longest lo hc)⟩
  · have billed := base_cost (m:=r) same
    have inc := bump (v:=cs.flatMap Column.versions) nd step
    change total (m.price lo) (u.filter (fun x => decide (x ∈ cs.flatMap Column.versions))) +
      (lastTick lo cs - lo) + 0 ≤ cost r cs + u.length*e
    omega

end Ticket.Fuse
