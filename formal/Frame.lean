import Handoff
import Issue
import Trajectory

namespace Ticket.Machine

def Arrival (m : Model) (t : Nat) (xs : IDs) :=
  ∀ x, xs.count x = if m.born x = t then 1 else 0

def Partition (m : Model) (t : Nat) (bs : List Bank) :=
  ∀ x, (contents (files bs)).count x = if m.born x < t then 1 else 0

structure State (m : Model) (s : Clocks) (t : Nat) (bs : List Bank) : Prop where
  valid : ∀ b ∈ bs, Fit m s t b
  partition : Partition m t bs
  floor : s.floor ≤ t
  unseen : ∀ x, t ≤ m.born x → s.release x ≤ t ∧ s.fence x ≤ t

theorem initial (m : Model) : State m blank 0 [] := by
  constructor <;> simp [Partition,blank]

theorem Arrival.here {m : Model} {t : Nat} {xs : IDs}
    (h : Arrival m t xs) {x : Nat} (mem : x ∈ xs) : m.born x = t := by
  have hi := tagged mem
  rw [h x] at hi
  split at hi <;> omega

theorem State.plan {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {xs : IDs}
    (st : State m s t bs) (batch : Arrival m t xs) :
    Plan m s t (takeAll t xs bs) := by
  apply take_plan st.valid
  intro x hx
  have eq := batch.here hx
  exact ⟨Nat.le_of_eq eq,st.unseen x (Nat.le_of_eq eq.symm)⟩

theorem State.counted {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {xs : IDs}
    (st : State m s t bs) (batch : Arrival m t xs)
    (x : Nat) :
    (takeAll t xs bs).stacked.count x + (contents (takeAll t xs bs).saved).count x =
      if m.born x < t+1 then 1 else 0 := by
  rw [(take_funds t xs bs).ids x,st.partition x,batch x]
  split <;> split <;> split <;> omega

theorem State.once {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {xs : IDs}
    (st : State m s t bs) (batch : Arrival m t xs) :
    Unique (takeAll t xs bs) := by
  intro x
  rw [st.counted batch x]
  split <;> omega

theorem Unique.core {a : Harvest} (once : Unique a) : a.stacked.Nodup := by
  apply contents_unique
  intro x
  have h := once x
  omega

theorem bank_nonempty {m : Model} {t : Nat} {s : Clocks} {bs : List Bank}
    (ok : ∀ b ∈ bs, Fit m s t b) :
    ∀ f ∈ files bs, f.xs ≠ [] ∧ t ≤ f.due := by
  intro f hf
  obtain ⟨b,mem,inside⟩ := List.mem_flatMap.mp hf
  obtain ⟨_,a,_,c⟩ := (ok b mem).all f inside
  exact ⟨a,c⟩

theorem one_frame {fs : List Chunk}
    (real : ∀ f ∈ fs, f.xs ≠ []) (nd : ∀ x, (contents fs).count x ≤ 1) :
    Path.Unique (fs.map Chunk.xs) ∧ ∀ f ∈ fs, f.xs.Nodup := by
  induction fs with
  | nil => simp [Path.Unique]
  | cons f fs ih =>
    obtain ⟨nonempty,more⟩ := List.forall_mem_cons.mp real
    have disjoint (x : Nat) : f.xs.count x + (contents fs).count x ≤ 1 := by
      simpa only [contents_cons,List.count_append] using nd x
    have tail : ∀ x, (contents fs).count x ≤ 1 := fun x => by
      have bound := disjoint x
      omega
    obtain ⟨unique,rest⟩ := ih more tail
    constructor
    · unfold Path.Unique
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,unique⟩
      intro ys mem same
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      have a := tagged hx
      have b := tagged (contents_mem hg (same.1 x hx))
      have e := disjoint x
      omega
    · rw [List.forall_mem_cons]
      refine ⟨contents_unique ?_,rest⟩
      intro x
      have lim := disjoint x
      omega

theorem Partition.frame {m : Model} {s : Clocks} {t : Nat} {bs : List Bank}
    (pt : Partition m (t+1) bs) (ok : ∀ b ∈ bs, Fit m s (t+1) b) :
    Path.FrameOK m 1 t (cover bs) := by
  have nd : ∀ x, (contents (files bs)).count x ≤ 1 := by
    intro x
    rw [pt x]
    split <;> omega
  obtain ⟨one,distinct⟩ := one_frame (fun f h => (bank_nonempty ok f h).1) nd
  refine ⟨one,?_,?_⟩
  · intro xs hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    refine ⟨distinct f hf,?_⟩
    intro x h
    have present := tagged (contents_mem hf h)
    rw [pt x] at present
    split at present <;> omega
  · intro x age
    have present : x ∈ contents (files bs) := by
      rw [← List.count_pos_iff,pt x]
      split <;> omega
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp present
    exact ⟨f.xs,List.mem_map.mpr ⟨f,hf,rfl⟩,hx⟩

theorem single_write (p : Nat → Nat) (xs : IDs) (fs : Path.Frame)
    (unique : Path.Unique fs) (same : ∀ f ∈ fs, f = xs) :
    total (total p) fs ≤ total p xs := by
  cases fs with
  | nil => simp
  | cons f fs =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp same
    have empty : fs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro g hg
      have eq : f = g := one.trans (more g hg).symm
      exact (List.pairwise_cons.mp unique).1 g hg (eq ▸ Path.Same.refl f)
    simp [empty,one]

theorem changed {m : Model} {s : Clocks} {t : Nat} {saved prev : List Chunk}
    {r : Chunk} {next : List Bank}
    (cr : Credited m s t r saved next) (keep : ∀ f ∈ saved, f ∈ prev)
    (fresh : Path.Unique (cover next)) :
    Path.charge m 1 t (prev.map Chunk.xs) (cover next) ≤
      2*r.mass + (files next).length := by
  obtain ⟨xs,bill,origin⟩ := cr.paid
  let news := Path.New (prev.map Chunk.xs) (cover next)
  have unique : Path.Unique news := fresh.filter _
  have agree : ∀ f ∈ news, f = xs := by
    intro f hf
    obtain ⟨here,never⟩ := Path.mem_new.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp here
    rcases origin g hg with old|same
    · exact False.elim (never ⟨g.xs,List.mem_map.mpr ⟨g,keep g old,rfl⟩,
        Path.Same.refl _⟩)
    · exact same
  have bound := Nat.le_trans (single_write (m.price t) xs news unique agree) bill
  unfold Path.charge Path.filePrice
  simp only [Nat.mul_one,cover,List.length_map]
  exact Nat.add_le_add_right bound (files next).length

/-- The bill can overcount a main file that remains unchanged. It makes
no assumption about how much the comparator has spent. -/
def emit (m : Model) (t : Nat) (a : Harvest) : Event :=
  a.receiptEvent (m.price t) t (a.limit (m.price t)) (2*a.limit (m.price t))

theorem emit_legal {m : Model} {t : Nat} {s : Clocks} {a : Harvest}
    (plan : Plan m s t a) (nd : Unique a) (floor : s.floor ≤ t) (stop : t < m.horizon) :
    Legal m s (emit m t a) :=
  Harvest.receipt_legal plan nd.core floor stop (Nat.le_refl _) (by omega)

theorem emit_changed (m : Model) (t : Nat) (s : Clocks) (a : Harvest) :
    Update s ((emit m t a).next m s) a (a.finish (m.price t) t) :=
  event_update m s a (emit m t a) (fun _ h => Harvest.label_out h)

theorem later_floor {m : Model} {t : Nat} {s : Clocks} {e : Event}
    (floor : s.floor ≤ t) (now : e.now = t) : (e.next m s).floor ≤ t+1 := by
  simp only [Event.next,now]
  split <;> omega

theorem later_unseen {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {e : Event}
    (st : State m s t bs) (leg : Legal m s e) (now : e.now = t) :
    ∀ x, t+1 ≤ m.born x → (e.next m s).release x ≤ t+1 ∧
      (e.next m s).fence x ≤ t+1 := by
  intro x new
  obtain ⟨r,f⟩ := st.unseen x (by omega)
  have unseen : ¬ m.born x ≤ e.now := by omega
  have no : ¬e.marks.any (fun a => !a.zero && a.x == x) = true := by
    intro bad
    obtain ⟨a,h,eq⟩ := List.any_eq_true.mp bad
    have ax := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).2
    obtain ⟨ready,issue,_⟩ := leg.1 a h
    have born := ready.1.1
    rw [ax] at born
    omega
  simp only [Event.next,if_neg no,if_neg unseen]
  omega

end Ticket.Machine
