import TSAction

namespace Ticket.Threshold
open Machine

def older (m : Model) (t : Nat) (h : Log) :=
  ∀ a ∈ h, m.born a.x ≤ a.issued ∧ a.issued<t

def freshTags (w : Nat → Nat) (t : Nat) (xs : IDs) :=
  (scheduleMarks w t t xs).map tag

def bornBox (w : Nat → Nat) (t : Nat) (xs : IDs) : Box :=
  let ks := freshTags w t xs
  ⟨xs,Mint t t ks,t+ks.length⟩

def accept (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Pool) :=
  if xs=[] then (⟨ps,[]⟩ : Out)
  else
    let b := bornBox w t xs
    addMarks b.jobs (replan t b [] ps)

theorem tags_unique {w : Nat → Nat} {t : Nat} {xs : IDs} (nd : xs.Nodup) :
    (freshTags w t xs).Nodup := by
  unfold freshTags List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (schedule_pairs w t t nd)
  intro a b ne eq
  exact ne.2 (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem tag_in {w : Nat → Nat} {t : Nat} {xs : IDs} {k : Tag}
    (mem : k ∈ freshTags w t xs) : k.1 ∈ xs ∧ k.2 < w k.1 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,_,_,live,_⟩ := schedule_spec ha
  exact ⟨hit,live⟩

variable {m : Model} {h : Log} {t : Nat} {xs : IDs} {ps : List Pool}

theorem arrival_open (past : older m t h) (input : Arrival m t xs) :
    ∀ k ∈ freshTags (m.price t) t xs, Open m h t t k := by
  intro k hk
  obtain ⟨hit,w⟩ := tag_in hk
  have now := input.here hit
  refine ⟨Nat.le_of_eq now,w,?_,?_⟩
  · intro a ha eq
    have before := past a ha
    have id : a.x=k.1 := congrArg Prod.fst eq
    rw [id] at before
    omega
  · intro a ha old
    have before := past a ha
    omega

theorem born_good (past : older m t h) (input : Arrival m t xs)
    (nd : xs.Nodup) (pos : 0 < total (m.price t) xs) :
    let b := bornBox (m.price t) t xs
    t < b.due ∧ BoxOK m h t t b.due b := by
  let ks := freshTags (m.price t) t xs
  have size : ks.length = total (m.price t) xs := by
    simp [ks,freshTags,schedule_length]
  change t<t+ks.length ∧ BoxOK m h t t (t+ks.length) ⟨xs,Mint t t ks,t+ks.length⟩
  refine ⟨by omega,by
    constructor
    · exact Nat.le_add_right _ _
    · exact Nat.le_refl _
    · rw [show (⟨xs,Mint t t ks,t+ks.length⟩ : Box).jobs=Mint t t ks by rfl,mint_size]
      omega
    · change Pure m h t (t+ks.length) xs (Mint t t ks)
      constructor
      · rw [mint_size,size]
      · unfold Distinct
        rw [mint_tags]
        exact tags_unique nd
      · intro a mem
        obtain ⟨hit,live⟩ := tag_in (mint_mem mem).1
        exact ⟨hit,live,Nat.le_of_eq (input.here hit)⟩
      · intro a mem b hb eq
        have valid := arrival_open past input _ (mint_mem mem).1
        exact Nat.le_trans (Nat.le_of_lt (valid.2.2.1 b hb eq)) (mint_mem mem).2.2.2.1
      · intro a mem b hb time
        have valid := arrival_open past input _ (mint_mem mem).1
        exact Nat.lt_of_lt_of_le (valid.2.2.2 b hb time) (Nat.le_add_right _ _)
    · intro u tu
      have ok := mint_room (t:=t) (s:=t) (ks:=ks) u
      rw [Nat.max_eq_right tu] at ok
      exact ok⟩

theorem accept_ok (past : older m t h) (input : Arrival m t xs)
    (stop : t<m.horizon) (ok : OK m h t ps)
    (nd : (xs++ids (fs ps)).Nodup)
    (pos : xs ≠ [] → 0 < total (m.price t) xs) :
    Action m h t xs ps (accept (m.price t) t xs ps) := by
  by_cases void : xs=[]
  · subst xs
    simpa only [accept,if_true] using Action.wait ok
  let b := bornBox (m.price t) t xs
  have distinct := (List.pairwise_append.mp nd).1
  obtain ⟨future,root⟩ := born_good past input distinct (pos void)
  have inv : (ids (b::([]++fs ps))).Nodup := nd
  obtain ⟨proof,_⟩ := replan_ok stop future root ok (by simp) inv
  have fair : More m h b.jobs :=
    mint_more stop (Nat.le_refl t) (tags_unique distinct) (arrival_open past input)
  have located : ∀ a ∈ b.jobs, a.issued=t ∧ a.tick<b.due := by
    intro a ha
    exact ⟨(mint_mem ha).2.1,(mint_mem ha).2.2.2.2⟩
  rw [accept,if_neg void]
  change Action m h t xs ps (addMarks b.jobs (replan t b [] ps))
  refine ⟨proof.close inv fair located (fun _ ha => ha),proof.inventory,?_,?_⟩
  · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ void
    have positive := List.length_pos_of_mem hi
    have n := proof.count
    simp only [seed,Site.stock,List.nil_append,List.length_cons] at n
    exact Nat.le_trans n (by omega)
  · intro pay small
    have estimate := proof.cost pay small
    have cost : pay b.ids ≤ b.jobs.length :=
      Nat.le_trans (small b.ids) (Nat.le_of_eq root.pure.tally)
    have clock : b.due-t=b.jobs.length := by simp [b,bornBox]; omega
    change fee pay (fs (replan t b [] ps).pools) +
       phi t (replan t b [] ps).pools ≤ _
    simp only [seed,Site.stock,Site.cash,List.nil_append,fee_cons,rent_cons,
      addMarks,List.length_append,phi] at estimate ⊢
    unfold b at *
    omega

#print axioms born_good
#print axioms accept_ok
end Ticket.Threshold
