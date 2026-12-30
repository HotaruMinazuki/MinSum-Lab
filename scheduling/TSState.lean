import TSScan

namespace Ticket.Threshold
open Machine

def Site.cash (a : Site) (t : Nat) :=
  a.base.due-t + rent t a.stock + extras a.outer

def sweep (a : Site) (t : Nat) := site t a.base a.locked a.todo a.outer

theorem sweep_stock (a : Site) (t : Nat) :
    ((sweep a t).stock).Perm a.stock := by
  have p := (split_perm (a.E t) a.outer).flatMap_right Pool.files
  change (fs (captured (a.E t) a.outer ++ free (a.E t) a.outer)).Perm _ at p
  rw [fs_add] at p
  unfold sweep site Site.stock
  simp only [List.append_assoc]
  exact List.Perm.cons _ (List.Perm.append_left _ (List.Perm.append_left _ p))

theorem sweep_cost (a : Site) (t : Nat) :
    (sweep a t).cash t ≤ a.cash t := by
  have eq := (stats_perm (sweep_stock a t) t).2.2.2.1
  have e : extras (captured (a.E t) a.outer ++ free (a.E t) a.outer) =
      extras a.outer := total_perm _ (split_perm _ _)
  rw [extras_add] at e
  unfold Site.cash
  rw [eq]
  change a.base.due-t+rent t a.stock + extras (free (a.E t) a.outer) ≤ _
  omega

theorem sweep_count (a : Site) (t : Nat) :
    (sweep a t).fuel = a.fuel := by
  have eq := (sweep_stock a t).length_eq
  simp only [Site.stock,List.length_cons,List.length_append,sweep,site,Site.fuel] at eq ⊢
  omega

theorem sweep_after {a : Site} {t : Nat} (good : After t a.outer) :
    After t (sweep a t).outer :=
  fun p hp => good p (free_mem.mp hp).1

structure ReadySite (m : Model) (h : Log) (t l : Nat) (a : Site) : Prop where
  time : t ≤ l
  future : t < a.base.due
  core : BoxOK m h t t a.base.due a.base
  locked : ∀ f ∈ a.locked, BoxOK m h t t (a.E t) f ∧ f.due ≤ l
  stamped : Stamped m h t (a.issued t)
  todo : ∀ f ∈ a.todo, BoxOK m h t l (a.E t) f
  idle : OK m h t a.outer
  floor : ∀ p ∈ a.outer, l ≤ p.wake
  unique : (ids a.stock).Nodup

def Away (a : Site) (t : Nat) := ∀ p ∈ a.outer, a.E t < p.cap

structure Solved (m : Model) (h : Log) (t : Nat) (a : Site) (z : Out) : Prop where
  fit : OK m h t z.pools
  clear : After t a.outer → After t z.pools
  guards : ∀ p ∈ z.pools, a.base.due ≤ p.cap
  issued : More m h z.marks
  written : ∀ b ∈ z.marks, b.issued=t ∧ a.base.due ≤ b.tick ∧
    ∀ p ∈ z.pools, b.tick<p.cap
  retained : ∀ b ∈ a.base.jobs ++ z.marks, b ∈ jobs (fs z.pools)
  inventory : (ids (fs z.pools)).Perm (ids a.stock)
  count : (fs z.pools).length ≤ a.stock.length
  cost : ∀ pay : IDs → Nat, (∀ k, pay k ≤ total (m.price t) k) →
    fee pay (fs z.pools)+phi t z.pools ≤ fee pay a.stock + a.cash t + 3*z.marks.length

variable {m : Model} {h : Log} {t l : Nat} {a : Site} {z : Out}

theorem ReadySite.sweep_ok (ok : ReadySite m h t l a) :
    ReadySite m h t l (sweep a t) ∧ Away (sweep a t) t := by
  constructor
  · refine ⟨ok.time,ok.future,ok.core,ok.locked,ok.stamped,?_,?_,?_,?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with prior|new
      · exact ok.todo f prior
      · obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp new
        obtain ⟨idle,bound⟩ := captured_mem.mp hp
        exact ((ok.idle p idle).all f inside).weaken (ok.floor p idle) bound
    · exact fun p hp => ok.idle p (free_mem.mp hp).1
    · exact fun p hp => ok.floor p (free_mem.mp hp).1
    · exact (((sweep_stock a t).flatMap_right Box.ids).symm).nodup ok.unique
  · exact fun p hp => (free_mem.mp hp).2

theorem Solved.back {b : Site} (ok : Solved m h t b z)
    (root : b.base=a.base) (inventory : b.stock.Perm a.stock)
    (fund : b.cash t ≤ a.cash t) (after : After t a.outer → After t b.outer) :
    Solved m h t a z := by
  have perm := stats_perm inventory t
  refine ⟨ok.fit,fun hf => ok.clear (after hf),?_,ok.issued,?_,?_,
          ok.inventory.trans perm.1,?_,?_⟩
  · rw [← root]
    exact ok.guards
  · rw [← root]
    exact ok.written
  · rw [← root]
    exact ok.retained
  · rw [← perm.2.1]
    exact ok.count
  · intro pay small
    have billed := ok.cost pay small
    rw [perm.2.2.2.2 pay] at billed
    omega

theorem Solved.unsweep (ok : Solved m h t (sweep a t) z) : Solved m h t a z :=
  ok.back rfl (sweep_stock a t) (sweep_cost a t) sweep_after

theorem ReadySite.pure (ok : ReadySite m h t l a) :
    Pure m h t (a.E t) (ids a.locked) (jobs a.locked) := by
  have nd := ok.unique
  rw [Site.stock,ids_cons,ids_add,ids_add] at nd
  have rest := (List.pairwise_append.mp nd).2.1
  exact pure_all (fun f hf => (ok.locked f hf).1.pure)
    (List.pairwise_append.mp (List.pairwise_append.mp rest).1).1

theorem ReadySite.last (ok : ReadySite m h t l a) (x : Mark)
    (hx : x ∈ jobs a.locked) : x.tick < l := by
  obtain ⟨f,hf,hit⟩ := List.mem_flatMap.mp hx
  obtain ⟨good,upper⟩ := ok.locked f hf
  exact Nat.lt_of_lt_of_le (good.fits.due good.low hit) upper

theorem ReadySite.under (ok : ReadySite m h t l a) {u : Nat} (tu : t ≤ u) :
    (left u (jobs a.locked)).length ≤ rent t a.locked := by
  suffices ∀ xs : List Box, xs ⊆ a.locked →
      (left u (jobs xs)).length ≤ rent t xs from this a.locked (fun _ i => i)
  intro xs
  induction xs with
  | nil => simp [left]
  | cons f xs ih =>
    intro sub
    have ft := (ok.locked f (sub List.mem_cons_self)).1.fits u tu
    have rest := ih (fun _ i => sub (List.mem_cons_of_mem _ i))
    rw [jobs_cons,left_add,List.length_append,rent_cons]
    omega

def rawGrow (a : Site) (x : Box) (ys : List Box) : Site :=
  ⟨a.base,a.locked++[x],ys,a.outer⟩

variable {x : Box} {ys : List Box}

theorem grow_stock (perm : a.todo.Perm (x::ys)) :
    (rawGrow a x ys).stock.Perm a.stock := by
  unfold Site.stock rawGrow
  simp only [List.append_assoc,List.singleton_append]
  exact List.Perm.cons _ (List.Perm.append_left _ (perm.symm.append_right _))

theorem grow_count (t : Nat) (perm : a.todo.Perm (x::ys)) :
    (a.grow t x ys).fuel + 1 = a.fuel := by
  change (sweep (rawGrow a x ys) t).fuel+1=_
  rw [sweep_count]
  have size := perm.length_eq
  simp only [rawGrow,Site.fuel,List.length_cons] at size ⊢
  omega

theorem Solved.shrink (ok : Solved m h t (a.grow t x ys) z)
    (perm : a.todo.Perm (x::ys)) : Solved m h t a z := by
  have simple : Solved m h t (rawGrow a x ys) z :=
    Solved.unsweep (a:=rawGrow a x ys) ok
  refine simple.back rfl (grow_stock perm) ?_ (fun id => id)
  have rentEq := (stats_perm (grow_stock perm) t).2.2.2.1
  unfold Site.cash
  rw [rentEq]
  exact Nat.le_refl _

theorem ReadySite.grow (ok : ReadySite m h t l a) (stop : t<m.horizon)
    (perm : a.todo.Perm (x::ys)) (soon : ∀ y ∈ ys, x.due ≤ y.due)
    (wake : ∀ p ∈ a.outer, x.due ≤ p.wake) :
    ReadySite m h t x.due (a.grow t x ys) ∧ Away (a.grow t x ys) t := by
  have old := ok.todo x (perm.mem_iff.mpr List.mem_cons_self)
  have tx := Nat.le_trans ok.time old.low
  have big : a.E t ≤ (rawGrow a x ys).E t := by
    simp only [Site.E,rawGrow,jobs_add,done_add,List.length_append]
    omega
  apply ReadySite.sweep_ok (a:=rawGrow a x ys)
  refine ⟨tx,ok.future,ok.core,?_,?_,?_,ok.idle,wake,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with earlier|here
    · obtain ⟨valid,lo⟩ := ok.locked g earlier
      exact ⟨valid.weaken (Nat.le_refl _) big,Nat.le_trans lo old.low⟩
    · have eq := List.mem_singleton.mp here
      subst g
      exact ⟨old.weaken ok.time big,Nat.le_refl _⟩
  · have openNew := old.pure.stamped (Nat.le_trans tx old.upto) stop
    have sum := ok.stamped.join openNew
    simp only [Site.issued,rawGrow,jobs_add,jobs_cons,jobs_nil,List.append_nil,issue_add]
    exact sum
  · intro f hf
    have valid := ok.todo f (perm.mem_iff.mpr (List.mem_cons_of_mem _ hf))
    exact ⟨soon f hf,Nat.le_trans valid.upto big,valid.positive,
      valid.pure.weaken big,valid.fits⟩
  · exact ((grow_stock perm).flatMap_right Box.ids).symm.nodup ok.unique

#print axioms ReadySite.sweep_ok
#print axioms ReadySite.grow
#print axioms Solved.shrink
end Ticket.Threshold
