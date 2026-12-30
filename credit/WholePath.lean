import WholeStep

/-! Conservation including multiplicity, and whole-file progress across
a full rational step. No assumption of monotone charges is needed here. -/
namespace Ticket.Machine.Whole
open Leftist Raw.Fractional

theorem assembled_count (r : Chunk) (fs : List Chunk) (bs : List Bank)
    (free : r.mass = 0 → fs = []) (x : Nat) :
    (contents (files (assemble r fs bs))).count x =
      r.xs.count x + (contents (fs ++ files bs)).count x := by
  by_cases zero : r.mass = 0
  · rw [assemble,if_pos zero,free zero]
    split
    · next nil => simp [nil]
    · simp [Bank.main,collect,List.count_append]
  · let q := ranked (fs ++ files (takeIn r.due bs))
    let z := pack q r.mass
    have perm : (z.1 ++ z.2 ++ files (leave r.due bs)).Perm (fs ++ files bs) := by
      have parts : (z.1 ++ z.2).Perm (fs ++ files (takeIn r.due bs)) := by
        unfold z q
        rw [packed_parts]
        exact ranked_perm _
      apply (parts.append_right _).trans
      rw [List.append_assoc]
      exact (adopt_perm r.due bs).append_left _
    rw [assemble,if_neg zero]
    change (contents (files (⟨r,collect z.1,z.2⟩ :: leave r.due bs))).count x = _
    rw [← count_facts perm x]
    simp [Bank.main,collect,List.count_append]

theorem flattened (bs : List Bank) : (cover bs).flatten = contents (files bs) := by
  unfold cover contents
  generalize files bs = fs
  induction fs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.flatten_cons,List.flatMap_cons,ih]

theorem permutation {bs : List Bank} (ok : Clean bs) (t : Nat) (p : Nat → Nat)
    (fresh : IDs) : (cover (execute t p fresh bs)).flatten.Perm (fresh ++ (cover bs).flatten) := by
  let a := takeAll t fresh bs
  have empty : (a.root p t).mass = 0 → a.pool = [] := by
    intro free
    change a.weight p + a.carry = 0 at free
    exact no_pool ok t fresh (show a.carry = 0 by omega)
  rw [flattened,flattened]
  apply List.perm_iff_count.mpr
  intro x
  change (contents (files (assemble (a.root p t) a.pool a.idle))).count x = _
  rw [assembled_count _ _ _ empty x,List.count_append]
  exact (take_funds t fresh bs).ids x

structure Merge (before : Path.Frame) (fresh : IDs) (after : Path.Frame) : Prop where
  whole : Coarsens (fresh::before) after
  files : ∀ f ∈ after, f ≠ []
  records : after.flatten.Perm (fresh ++ before.flatten)

theorem Merge.old {A B : Path.Frame} {fresh : IDs} (z : Merge A fresh B) :
    Coarsens A B := fun f hf => z.whole f (List.mem_cons_of_mem _ hf)

theorem Merge.batch {A B : Path.Frame} {fresh : IDs} (z : Merge A fresh B) :
    Intact fresh B := z.whole fresh List.mem_cons_self

theorem Merge.blank {A B C : Path.Frame} {fresh : IDs} (a : Merge A fresh B) (b : Merge B [] C) :
    Merge A fresh C := ⟨a.whole.trans b.old,b.files,b.records.trans a.records⟩

theorem Merge.perm {A B A' B' : Path.Frame} {fresh : IDs} (z : Merge A fresh B)
    (left : A'.Perm A) (right : B'.Perm B) : Merge A' fresh B' := by
  refine ⟨?_,fun f hf => z.files f (right.subset hf),?_⟩
  · intro f hf ne
    obtain ⟨g,hg,sub⟩ := z.whole f ((List.Perm.cons fresh left).subset hf) ne
    exact ⟨g,right.symm.subset hg,sub⟩
  · exact right.flatten.trans (z.records.trans (left.symm.flatten.append_left fresh))

structure Stable (bs : List Bank) : Prop where
  zero : Clean bs
  real : Leftist.Real bs

theorem Stable.scale {bs : List Bank} (ok : Stable bs) {k : Nat} (pos : 0 < k) :
    Stable (bs.map (Scale.bank k)) := by
  have hold : Leftist.Holds (contents (files bs)) bs := ⟨ok.real,fun _ => Nat.le_refl _⟩
  exact ⟨clean_scale ok.zero pos,(scaled_holds hold k).real⟩

theorem Stable.after {bs : List Bank} (ok : Stable bs) (t : Nat) (p : Nat → Nat)
    (fresh : IDs) :
    Stable (execute t p fresh bs) ∧ Merge (cover bs) fresh (cover (execute t p fresh bs)) := by
  have real : Leftist.Real (execute t p fresh bs) := real_after ok.real p
  refine ⟨⟨clean_after ok.zero t fresh p,real⟩,tick ok.zero t p fresh,?_,
    permutation ok.zero t p fresh⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact real_files real _ hg

theorem blanks {bs : List Bank} {A : Path.Frame} {fresh : IDs}
    (ok : Stable bs) (start : Merge A fresh (cover bs)) (t : Nat) (p : Nat → Nat) (n : Nat) :
    Stable (Jump.blankRun p t bs n) ∧ Merge A fresh (cover (Jump.blankRun p t bs n)) := by
  induction n generalizing t bs with
  | zero => exact ⟨ok,start⟩
  | succ n ih =>
    obtain ⟨valid,merge⟩ := ok.after t p []
    exact ih valid (start.blank merge) (t+1)

theorem interval {bs : List Bank} {n : Nat} (ok : Stable bs) (pos : 0 < n)
    (t : Nat) (p : Nat → Nat) (fresh : IDs) :
    Stable (Jump.segment p t fresh bs n) ∧
    Merge (cover bs) fresh (cover (Jump.segment p t fresh bs n)) := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Jump.segment,Jump.fast_eq]
    obtain ⟨valid,first⟩ := ok.after t p fresh
    exact blanks valid first (t+1) p n

theorem step {c : Live} (ok : Stable c.pools) (pos : 0 < c.grid) (i : Nat)
    (fresh : IDs) (fees : Nat → Fee) :
    let r := fastUpdate c i fresh fees
    Stable r.pools ∧ 0 < r.grid ∧ Merge (cover c.pools) fresh (cover r.pools) := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  have hp : 0 < d := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt pos) (Nat.ne_of_gt (common_pos _)))
  have eq : c.grid*(d/c.grid) = d := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have kpos : 0 < d/c.grid := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt hp))
  obtain ⟨valid,whole⟩ := interval (ok.scale kpos) hp (i*d) (fun x => (fees x).units d) fresh
  rw [Scale.cover_scale] at whole
  exact ⟨valid,hp,whole⟩

inductive Runs : Path.Frame → List IDs → List Path.Frame → Prop
  | nil (prev : Path.Frame) : Runs prev [] []
  | cons {prev now : Path.Frame} {fresh : IDs} {xs : List IDs} {fs : List Path.Frame} :
      Merge prev fresh now → Runs now xs fs → Runs prev (fresh::xs) (now::fs)

theorem Runs.perm {prev alt : Path.Frame} {xs : List IDs} {fs gs : List Path.Frame}
    (run : Runs prev xs fs) (head : alt.Perm prev) (eq : View.Reorder gs fs) : Runs alt xs gs := by
  induction run generalizing alt gs with
  | nil => cases eq; exact .nil _
  | cons first tail ih =>
    cases eq with
    | cons now rest => exact .cons (first.perm head now) (ih now rest)

theorem schedule {c : Live} (ok : Stable c.pools) (pos : 0 < c.grid) (i : Nat)
    (xs : List IDs) (p : Tape) :
    Runs (cover c.pools) xs (fastConsume p i c xs) := by
  induction xs generalizing c i with
  | nil => exact .nil _
  | cons fresh xs ih =>
    obtain ⟨valid,hp,merge⟩ := step ok pos i fresh (p i)
    exact .cons merge (ih valid hp (i+1))

theorem rational (xs : List IDs) (p : Tape) : Runs [] xs (accelerated xs p) := by
  have initial : Stable [] := ⟨by intro b h; contradiction,by intro b h; contradiction⟩
  exact schedule (c:=Raw.Fractional.empty) initial Nat.zero_lt_one 0 xs p

theorem heap {xs : List IDs} (u : Raw.valid xs) (p : Tape) :
    Runs [] xs (Leftist.online xs p) := by
  rw [Leftist.online_eq u,Stack.online_eq]
  exact rational _ _

theorem view {xs : List IDs} (u : Raw.valid xs) (p : Tape) :
    Runs [] xs (View.online xs p) := (heap u p).perm .nil (View.online_perm _ _)

#print axioms permutation
#print axioms interval
#print axioms step
#print axioms rational
#print axioms heap
#print axioms view
end Ticket.Machine.Whole

