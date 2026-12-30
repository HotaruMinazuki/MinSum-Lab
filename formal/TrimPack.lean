import TrimRun

/-! Keep a separate account for materialization. In the final scan,
locked rent fits within one base deadline. This permits a smaller
coefficient of two on issued work if reads are charged separately. -/
namespace Ticket.Threshold.Changing
open Machine

variable {m : Model} {h : Log} {t l n : Nat} {a : Site} {z : Out}

def Packed (m : Model) (t : Nat) (a : Site) (z : Out) :=
  ∀ pay : IDs → Nat, (∀ k, pay k ≤ total (m.price t) k) →
    fee pay (fs z.pools) + extras z.pools ≤
    fee pay a.stock + (a.base.due-t) + extras a.outer + 2*z.marks.length

theorem unpack (solved : Packed m t (sweep a t) z) : Packed m t a z := by
  intro pay small
  have pay0 := solved pay small
  rw [(stats_perm (sweep_stock a t) t).2.2.2.2 pay] at pay0
  have e : extras (captured (a.E t) a.outer ++ free (a.E t) a.outer) =
      extras a.outer := total_perm _ (split_perm _ _)
  rw [extras_add] at e
  change fee pay (fs z.pools) + extras z.pools ≤
    fee pay a.stock + (a.base.due-t) + extras (free (a.E t) a.outer) + _ at pay0
  omega

theorem shrink {x : Box} {ys : List Box} (solved : Packed m t (a.grow t x ys) z)
    (perm : a.todo.Perm (x::ys)) : Packed m t a z := by
  intro pay small
  have before := unpack (a:=rawGrow a x ys) solved pay small
  rw [(stats_perm (grow_stock perm) t).2.2.2.2 pay] at before
  exact before

theorem bring (ok : ReadySite m h t l a)
    (room : t+rent t a.locked ≤ a.base.due)
    (pay : IDs → Nat) (small : ∀ k, pay k ≤ total (m.price t) k) :
    pay (a.made t).ids + a.certain t ≤ a.base.due-t+2*(a.issued t).length := by
  have price := ok.pack_fee pay small
  simp only [Site.E,Site.issued,issue_length] at price ⊢
  omega

theorem finish (ok : ReadySite m h t l a)
    (room : t+rent t a.locked ≤ a.base.due) (wake : Nat) :
    Packed m t a (a.finish t wake) := by
  intro pay small
  have lim := bring ok room pay small
  unfold Site.finish
  split <;> simp only [Site.stock,fs_cons,List.nil_append,fee_cons,fee_add,
    extras_cons,List.length_nil] <;> omega

theorem attach {p : Pool} {ps : List Pool} (ok : ReadySite m h t l a)
    (room : t+rent t a.locked ≤ a.base.due) (perm : a.outer.Perm (p::ps)) :
    Packed m t a (a.attach t p ps) := by
  intro pay small
  have lim := bring ok room pay small
  have eq : extras a.outer = extras (p::ps) := total_perm _ perm
  have eq2 : fee pay (fs a.outer) = fee pay (fs (p::ps)) :=
    (stats_perm (perm.flatMap_right Pool.files) t).2.2.2.2 pay
  unfold Site.attach
  simp only
  split <;> simp only [Site.stock,fs_cons,List.nil_append,fee_nil,fee_cons,fee_add,
    extras_cons] at eq eq2 ⊢ <;> omega

theorem packed_plan (stop : t<m.horizon) (ok : ReadySite m h t l a)
    (room : t+rent t a.locked ≤ a.base.due) (n : Nat) : Packed m t a (plan t a n) := by
  induction n generalizing a l with
  | zero => exact finish ok room _
  | succ n ih =>
    have rule := pick_ok (a.gap t) a.todo a.outer
    rw [plan]
    cases eq : pick (a.gap t) a.todo a.outer with
    | stop => exact finish ok room _
    | park p others =>
      rw [eq,Choice] at rule
      exact attach ok room rule.1
    | take x tail =>
      rw [eq,Choice] at rule
      obtain ⟨perm,first,before,wake⟩ := rule
      obtain ⟨new,_⟩ := ok.grow stop perm before wake
      have fits : t+rent t (a.grow t x tail).locked ≤ (a.grow t x tail).base.due := by
        change t+rent t (a.locked++[x]) ≤ a.base.due
        rw [rent_add,rent_cons,rent_nil]
        unfold Site.gap at first
        omega
      apply shrink (x:=x) (ys:=tail) _ perm
      dsimp only
      split
      · exact finish new fits _
      · exact ih new fits

theorem packed_replan {b : Box} {xs : List Box} {ps : List Pool}
    (stop : t<m.horizon) (late : t<b.due) (core : BoxOK m h t t b.due b)
    (outer : OK m h t ps) (rest : ∀ f ∈ xs, BoxOK m h t t b.due f)
    (once : (ids (b::(xs++fs ps))).Nodup) :
    Packed m t (seed b xs ps) (replan t b xs ps) := by
  have start : ReadySite m h t t (seed b xs ps) := by
    refine ⟨Nat.le_refl _,late,core,?_,?_,?_,outer,?_,once⟩
    · simp [seed]
    · simp [Stamped,Site.issued,seed,issue,done,Mint]
    · simpa [Site.E,seed,done] using rest
    · exact fun p hp => (outer p hp).wake
  exact unpack (packed_plan stop start.sweep_ok.1
    (by simpa [sweep,seed,site] using Nat.le_of_lt late) _)

#print axioms bring
#print axioms packed_plan
#print axioms packed_replan
end Ticket.Threshold.Changing
