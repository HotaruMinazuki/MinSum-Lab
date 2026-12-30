import TSAll
import Compact

/-! Price decreases on the threshold schedule. Only units of height
strictly below the new price survive. Old appointments and deadlines
do not move when the table is thinned. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def keep (w : Nat → Nat) (a : Mark) := decide (a.height < w a.x)
def thin (w : Nat → Nat) (js : Log) := js.filter (keep w)
def trim (w : Nat → Nat) (f : Box) : Box := { f with jobs := thin w f.jobs }
def revise (w : Nat → Nat) (p : Pool) : Pool :=
  let b := trim w p.root
  ⟨b,p.rest.map (trim w),p.wake,
    p.bonus + ((done p.wake p.root.jobs).length - (done p.wake b.jobs).length)⟩
def cut (w : Nat → Nat) (ps : List Pool) := ps.map (revise w)

@[simp] theorem thin_mem {w : Nat → Nat} {a : Mark} {js : Log} :
    a ∈ thin w js ↔ a ∈ js ∧ a.height < w a.x := by simp [thin,keep]

theorem thin_before (w : Nat → Nat) (js : Log) (u : Nat) :
    (left u (thin w js)).length ≤ (left u js).length := by
  exact (List.filter_sublist.filter _).length_le

theorem charge (w : Nat → Nat) (js : Log) (u : Nat) :
    (done u js).length - (done u (thin w js)).length + (thin w js).length ≤ js.length := by
  have a := volume u js
  have b := volume u (thin w js)
  have c := thin_before w js u
  have d : (thin w js).length ≤ js.length := List.length_filter_le _ _
  omega

theorem tag_limit {a b : List Tag} (nd : a.Nodup) (sub : a ⊆ b) : a.length ≤ b.length := by
  apply capacity id _ _ (fun _ h => sub h)
  exact nd

theorem complete {a b : List Tag} (nd : a.Nodup) (sub : a ⊆ b)
    (len : a.length=b.length) : b ⊆ a := by
  intro y hy
  apply Classical.byContradiction
  intro no
  have more := tag_limit (a:=y::a) (b:=b) (List.nodup_cons.mpr ⟨no,nd⟩)
    (fun _ mem => by rcases List.mem_cons.mp mem with rfl|h; exact hy; exact sub h)
  rw [List.length_cons] at more
  omega

theorem fresh_mem {k : Tag} {w : Nat → Nat} {xs : IDs} {t : Nat} :
    k ∈ freshTags w t xs ↔ k.1 ∈ xs ∧ k.2 < w k.1 := by
  refine ⟨tag_in,?_⟩
  rintro ⟨hit,small⟩
  obtain ⟨a,ha,x,y⟩ := schedule_unit (t:=t) (start:=t) hit small
  exact List.mem_map.mpr ⟨a,ha,Prod.ext x y⟩

variable {m : Model} {h js : Log} {xs : IDs} {t c : Nat}

theorem all_tags (p : Pure m h t c xs js) :
    freshTags (m.price t) t xs ⊆ js.map tag := by
  apply complete p.separate
  · intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    exact fresh_mem.mpr ⟨(p.member a ha).1,(p.member a ha).2.1⟩
  · simp [freshTags,schedule_length,p.tally]

theorem thin_separate (w : Nat → Nat) (p : Pure m h t c xs js) :
    Distinct (thin w js) :=
  (List.pairwise_append.mp
    (show ((thin w js).map tag ++ (js.filter (fun a => !keep w a)).map tag).Nodup by
      rw [← List.map_append]
      exact ((List.filter_append_perm (keep w) js).map tag).symm.nodup p.separate)).1

theorem thin_amount (p : Pure m h t c xs js) (nd : xs.Nodup)
    {w : Nat → Nat} (less : ∀ x ∈ xs, w x ≤ m.price t x) :
    total w xs = (thin w js).length := by
  have eq : (freshTags w t xs).length = total w xs := by simp [freshTags,schedule_length]
  have len : ((thin w js).map tag).length = (thin w js).length := List.length_map _
  rw [← eq,← len]
  apply Nat.le_antisymm
  · apply tag_limit (tags_unique nd)
    intro k hk
    obtain ⟨hit,small⟩ := fresh_mem.mp hk
    have old : k ∈ freshTags (m.price t) t xs :=
      fresh_mem.mpr ⟨hit,Nat.lt_of_lt_of_le small (less _ hit)⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (all_tags p old)
    exact List.mem_map.mpr ⟨a,thin_mem.mpr ⟨ha,small⟩,rfl⟩
  · apply tag_limit (thin_separate w p)
    intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    obtain ⟨before,now⟩ := thin_mem.mp ha
    exact fresh_mem.mpr ⟨(p.member a before).1,now⟩

theorem thin_pure (p : Pure m h t c xs js) (nd : xs.Nodup)
    (less : ∀ x ∈ xs, m.price (t+1) x ≤ m.price t x) :
    Pure m h (t+1) c xs (thin (m.price (t+1)) js) := by
  constructor
  · exact thin_amount p nd less
  · exact thin_separate _ p
  · intro a ha
    obtain ⟨before,now⟩ := thin_mem.mp ha
    obtain ⟨whereA,_,age⟩ := p.member a before
    exact ⟨whereA,now,by omega⟩
  · exact fun a ha => p.earlier a (thin_mem.mp ha).1
  · exact fun a ha => p.guard a (thin_mem.mp ha).1

#print axioms charge
#print axioms all_tags
#print axioms thin_amount
#print axioms thin_pure
end Ticket.Threshold.Changing
