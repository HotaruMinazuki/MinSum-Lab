import Std

/-!
Selected finite lemmas for the atom-by-atom partial-merge variant.
Time and weight are integer multiples of a common rational unit.
This file does not assume the executable Python implementation is correct.
-/
namespace PartialAudit

/- A record has exactly one logical atom. An atom has exactly one responsible
file. Contents of stale physical files need not partition the records. -/
structure Layout (Record Atom : Type) where
  atom : Record → Atom
  file : Atom → Nat
  stored : Nat → Record → Prop

variable {R A Z : Type}

def Covers (p : Layout R A) : Prop :=
  ∀ x, p.stored (p.file (p.atom x)) x

/-- Write selected responsibilities and a possible batch of zero attachments
into a fresh file. Existing file contents have no new records added. -/
def move (p : Layout R A) (sel : A → Bool) (new : Nat) (host : A) :
    Layout (Sum R Z) A where
  atom := Sum.elim p.atom (fun _ => host)
  file := fun a => if sel a then new else p.file a
  stored := fun f x =>
    if f = new then Sum.elim (fun r => sel (p.atom r) = true) (fun _ => True) x
    else Sum.elim (p.stored f) (fun _ => False) x

theorem move_covered {p : Layout R A} {sel : A → Bool} {new : Nat} {host : A}
    (ok : Covers p) (fresh : ∀ a, p.file a ≠ new) (selected : sel host = true) :
    Covers (move (Z := Z) p sel new host) := by
  intro x
  cases x with
  | inl r =>
    cases h : sel (p.atom r) <;> simp [move, h, fresh, ok r]
  | inr z => simp [move, selected]

theorem old_file_frozen (p : Layout R A) (sel : A → Bool) (new : Nat) (host : A)
    {f : Nat} (old : f ≠ new) :
    (∀ x, (move (Z := Z) p sel new host).stored f (.inl x) ↔ p.stored f x) ∧
    (∀ z : Z, ¬(move (Z := Z) p sel new host).stored f (.inr z)) := by
  simp [move, old]

theorem nonselected_stays (p : Layout R A) (sel : A → Bool) (new : Nat) (host : A)
    {a : A} (h : sel a = false) :
    (move (Z := Z) p sel new host).file a = p.file a := by
  simp [move, h]

theorem file_locality (p : Layout R A) (sel : A → Bool) (new : Nat) (host : A)
    (pool : A → Nat) (fresh : ∀ a, p.file a ≠ new)
    (old : ∀ a b, p.file a = p.file b → pool a = pool b)
    (selected : ∀ a, sel a = true → pool a = pool host) :
    ∀ a b, (move (Z := Z) p sel new host).file a =
      (move (Z := Z) p sel new host).file b → pool a = pool b := by
  intro a b h
  cases ha : sel a <;> cases hb : sel b <;> simp [move, ha, hb] at h
  · exact old a b h
  · exact (fresh a h).elim
  · exact (fresh b h.symm).elim
  · exact (selected a ha).trans (selected b hb).symm

/- Prefix at the moment of the latest pack. -/
def tally (q : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => q a + tally q xs

theorem tally_append (q : A → Nat) (xs ys : List A) :
    tally q (xs ++ ys) = tally q xs + tally q ys := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih => simp [tally, ih, Nat.add_assoc]

def readyMass (mass due : A → Nat) (t : Nat) (a : A) :=
  if due a ≤ t then mass a else 0

theorem prefix_ready (mass due : A → Nat) (t : Nat) (xs : List A)
    (ready : ∀ a ∈ xs, due a ≤ t) :
    tally (readyMass mass due t) xs = tally mass xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := ready a (by simp)
    have hh := ih (by intro b hb; exact ready _ (by simp [hb]))
    simp [tally, hh, readyMass, h] at *

theorem outside_unripe (mass due : A → Nat) (t T : Nat) (xs : List A)
    (b : A) (ys : List A)
    (before : ∀ a ∈ xs, due a ≤ due b)
    (after : ∀ a ∈ ys, due b ≤ due a)
    (maximal : T ≤ tally mass xs + mass b)
    (stable : tally (readyMass mass due t) (xs ++ b :: ys) < T) :
    ∀ a ∈ b :: ys, t < due a := by
  intro a ha
  have first : due b ≤ due a := by
    rcases List.mem_cons.mp ha with h | h
    · simp [h]
    · exact after a h
  by_cases ripe : due b ≤ t
  · have all := prefix_ready mass due t xs (by
      intro c hc
      exact Nat.le_trans (before c hc) ripe)
    rw [tally_append, all, tally] at stable
    have key : readyMass mass due t b = mass b := by simp [readyMass, ripe]
    omega
  · omega

/-- In every surviving file choose the owner, or any of its atoms if
this file differs from the owner's file. -/
theorem file_witness (file due : A → Nat) (owner : A) (t : Nat) (xs ys : List A)
    (active : t < due owner)
    (packed : ∀ a ∈ xs, file a = file owner)
    (outside : ∀ a ∈ ys, t < due a)
    (f : Nat) (live : ∃ a ∈ xs ++ ys, file a = f) :
    ∃ a, file a = f ∧ t < due a := by
  obtain ⟨a, ha, eq⟩ := live
  rcases List.mem_append.mp ha with h | h
  · exact ⟨owner, (packed a h).symm.trans eq, active⟩
  · exact ⟨a, eq, outside a h⟩

theorem disjoint_witnesses (file : A → Nat) (choose : Nat → A)
    (fs : List Nat) (ok : ∀ f ∈ fs, file (choose f) = f) (distinct : fs.Nodup) :
    (fs.map choose).Nodup ∧ (fs.map choose).length = fs.length := by
  constructor
  · induction fs with
    | nil => simp
    | cons f fs ih =>
      have hh := List.nodup_cons.mp distinct
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨g, hg, eq⟩ := List.mem_map.mp h
        have eg := ok g (by simp [hg])
        have ef := ok f (by simp)
        rw [eq, ef] at eg
        exact hh.1 (eg.symm ▸ hg)
      · exact ih (by intro g hg; exact ok _ (by simp [hg])) hh.2
  · simp

/- Residual owner rewrites, zero archive, and telescoping costs. -/
structure Residual where
  owner : Nat
  threshold : Nat
  charge : Nat
  released : Nat
  owner_le : owner ≤ threshold
  charged : charge ≤ owner + threshold
  trigger : threshold ≤ released

theorem repair_all (rs : List Residual) :
    tally Residual.charge rs ≤ 2*tally Residual.released rs := by
  induction rs with
  | nil => simp [tally]
  | cons r rs ih =>
    rw [tally, tally]
    have := r.owner_le
    have h := r.charged
    have j := r.trigger
    omega

theorem zero_with_residual (rs : List Residual) (M : Nat)
    (no_double_use : tally Residual.released rs ≤ M) :
    tally Residual.charge rs ≤ 2*M := by
  have := repair_all rs
  omega

theorem zero_wait (u endTime M : Nat) (valid : u ≤ endTime) :
    endTime-u ≤ 2*M + (endTime-(u+M)) := by omega

theorem guard_order (atomStart witnessBirth latestBirth : Nat)
    (trigger endTime inherited M now : Nat)
    (latest : witnessBirth ≤ latestBirth)
    (held : witnessBirth ≤ atomStart → endTime ≤ inherited)
    (byTrigger : inherited ≤ trigger + M)
    (paying : trigger + M ≤ now) (running : now < endTime) :
    atomStart < latestBirth := by
  by_cases h : witnessBirth ≤ atomStart
  · have := held h
    omega
  · omega

theorem positive_local (M w life write : Nat)
    (schedule : life = M+w) (charge : write ≤ w+life) :
    write + life + 2*w ≤ 5*w + 2*M := by omega

structure Bill where
  issued : Nat
  taken : Nat
  charge : Nat
  local_bound : charge + 2*issued ≤ 5*issued + 2*taken

inductive Run : Nat → List Bill → Nat → Prop where
  | empty (s : Nat) : Run s [] s
  | advance {before after finalState : Nat} {b : Bill} {tail : List Bill}
      (balance : before+b.issued = after+b.taken)
      (rest : Run after tail finalState) : Run before (b :: tail) finalState

theorem telescope {s t : Nat} {trace : List Bill} (ok : Run s trace t) :
    tally Bill.charge trace + 2*t ≤ 5*tally Bill.issued trace + 2*s := by
  induction ok with
  | empty => simp [tally]
  | @advance before after finalState b tail balance rest ih =>
    have := b.local_bound
    rw [tally, tally]
    omega

theorem empty_start {t : Nat} {trace : List Bill} (ok : Run 0 trace t) :
    tally Bill.charge trace + 2*t ≤ 5*tally Bill.issued trace := by
  simpa using telescope ok

/- Arbitrary per-step snapshots. The physical contents of a selected file
are one column. Its virtual presence can change many times between outputs. -/
def entering (was now : Bool) (p : Nat) : Nat :=
  if !was && now then p else 0

theorem bridge (a b c : Bool) (high low : Nat) (decreasing : low ≤ high) :
    entering a c low ≤ entering a b high + entering b c low := by
  cases a <;> cases b <;> cases c <;> simp [entering, decreasing]

inductive Path (lowest : Nat) : Bool → Bool → Nat → Prop where
  | stay (a : Bool) : Path lowest a a 0
  | event {a b c : Bool} {sum p : Nat} (price : lowest ≤ p)
      (rest : Path lowest b c sum) :
      Path lowest a c (entering a b p + sum)

theorem snapshot_write {p cost : Nat} {a z : Bool} (tr : Path p a z cost) :
    entering a z p ≤ cost := by
  induction tr with
  | stay a => cases a <;> simp [entering]
  | @event a b c sum price higher rest ih =>
    have := bridge a b c price p higher
    omega

structure Segment where
  duration : Nat
  reads : Nat

theorem snapshot_read (k : Nat) (xs : List Segment)
    (minimum : ∀ seg ∈ xs, k ≤ seg.reads) :
    k * tally Segment.duration xs ≤
      tally (fun seg => seg.reads * seg.duration) xs := by
  induction xs with
  | nil => simp [tally]
  | cons seg xs ih =>
    have h := Nat.mul_le_mul_right seg.duration (minimum seg (by simp))
    have r := ih (by intro s hs; exact minimum s (by simp [hs]))
    rw [tally, Nat.mul_add, tally]
    omega

#print axioms move_covered
#print axioms old_file_frozen
#print axioms nonselected_stays
#print axioms file_locality
#print axioms outside_unripe
#print axioms file_witness
#print axioms disjoint_witnesses
#print axioms zero_with_residual
#print axioms zero_wait
#print axioms guard_order
#print axioms positive_local
#print axioms empty_start
#print axioms snapshot_write
#print axioms snapshot_read
end PartialAudit
