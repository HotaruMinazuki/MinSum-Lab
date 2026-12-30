import TSLog

/-! Last service assigned to each unit. The data file contains complete
    version IDs. The timer uses marks and does not partition the data. -/
namespace Ticket.Threshold
open Machine

abbrev Log := List Mark

def expired (t : Nat) (a : Mark) := decide (a.tick < t)
def done (t : Nat) (js : Log) := js.filter (expired t)
def left (t : Nat) (js : Log) := js.filter (fun a => !expired t a)
def issue (t s : Nat) (js : Log) := Mint t s ((done t js).map tag)
def renew (t s : Nat) (js : Log) := issue t s js ++ left t js

@[simp] theorem done_mem {a : Mark} {t : Nat} {js : Log} :
    a ∈ done t js ↔ a ∈ js ∧ a.tick<t := by simp [done,expired]

@[simp] theorem left_mem {a : Mark} {t : Nat} {js : Log} :
    a ∈ left t js ↔ a ∈ js ∧ t ≤ a.tick := by simp [left,expired]

@[simp] theorem done_add (t : Nat) (x y : Log) :
    done t (x++y) = done t x ++ done t y := by simp [done]

@[simp] theorem left_add (t : Nat) (x y : Log) :
    left t (x++y) = left t x ++ left t y := by simp [left]

@[simp] theorem volume (t : Nat) (js : Log) :
    (done t js).length + (left t js).length = js.length :=
  split_count js (expired t)

@[simp] theorem issue_length (t s : Nat) (js : Log) :
    (issue t s js).length = (done t js).length := by simp [issue]

@[simp] theorem renew_length (t s : Nat) (js : Log) :
    (renew t s js).length = js.length := by simp [renew]

theorem mint_add (t s : Nat) (x y : List Tag) :
    Mint t s (x++y) = Mint t s x ++ Mint t (s+x.length) y := by
  induction x generalizing s with
  | nil => simp [Mint]
  | cons k ks ih =>
    simp only [List.cons_append,Mint,ih,List.length_cons]
    rw [show s+1+ks.length=s+(ks.length+1) by omega]

theorem issue_add (t s : Nat) (x y : Log) :
    issue t s (x++y) = issue t s x ++ issue t (s+(done t x).length) y := by
  simp only [issue,done_add,List.map_append,mint_add,List.length_map]

theorem unique_tag {a b : Mark} {js : Log} (nd : Distinct js)
    (ha : a ∈ js) (hb : b ∈ js) (eq : tag a = tag b) : a=b := by
  induction js with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl|inA <;> rcases List.mem_cons.mp hb with rfl|inB
    · rfl
    · exact False.elim (first (List.mem_map.mpr ⟨b,inB,eq.symm⟩))
    · exact False.elim (first (List.mem_map.mpr ⟨a,inA,eq⟩))
    · exact ih tail inA inB

theorem distinct_renew {t s : Nat} {js : Log} (nd : Distinct js) :
    Distinct (renew t s js) := by
  have good := ((List.filter_append_perm (expired t) js).map tag).symm.nodup nd
  unfold Distinct
  rw [renew,List.map_append,issue,mint_tags]
  rw [List.map_append] at good
  exact good

def Room (t e : Nat) (js : Log) :=
  ∀ u, t ≤ u → (left u js).length ≤ e-u

theorem Room.due {t e : Nat} {js : Log}
    (fit : Room t e js) (time : t ≤ e) {a : Mark} (ha : a ∈ js) :
    a.tick < e := by
  apply Nat.lt_of_not_ge
  intro h
  have mem := left_mem.mpr ⟨ha,h⟩
  have positive := List.length_pos_of_mem mem
  have bound := fit e time
  omega

theorem Room.later {t e f v : Nat} {js : Log} (fit : Room t e js)
    (tv : t ≤ v) (ef : e ≤ f) : Room v f js := by
  intro u vu
  have h := fit u (Nat.le_trans tv vu)
  omega

theorem left_sub {t u : Nat} {js : Log} (tu : t ≤ u) :
    left u (left t js) = left u js := by
  unfold left
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases e : a.tick<t
  · simp [expired,e,show a.tick<u by omega]
  · simp [expired,e]

theorem mint_room {t s : Nat} {ks : List Tag} (u : Nat) :
    (left u (Mint t s ks)).length ≤ s+ks.length-max s u := by
  induction ks generalizing s with
  | nil => simp [Mint,left]
  | cons k ks ih =>
    have tail := ih (s:=s+1)
    by_cases e : s<u
    · have skip : left u (Mint t s (k::ks)) = left u (Mint t (s+1) ks) := by
        simp [Mint,left,expired,e]
      rw [skip,List.length_cons]
      omega
    · have keep : left u (Mint t s (k::ks)) =
          ⟨k.1,k.2,t,s,false⟩ :: left u (Mint t (s+1) ks) := by
        simp [Mint,left,expired,e]
      rw [keep,List.length_cons,List.length_cons]
      omega

theorem Room.renewed {t s : Nat} {js : Log} (fit : Room t s js) :
    Room t (s+(done t js).length) (renew t s js) := by
  intro u tu
  have mint := mint_room (t:=t) (s:=s) (ks:=(done t js).map tag) u
  rw [List.length_map] at mint
  have old := fit u tu
  rw [renew,left_add,List.length_append,left_sub tu]
  unfold issue
  omega

theorem ready_at {t f s : Nat} {js : Log}
    (all : ∀ a ∈ js, a.tick < f) (later : f ≤ s) :
    done f (renew t s js) = left t js := by
  have notYet : done f (issue t s js) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨mem,low⟩ := done_mem.mp ha
    have lo := (mint_mem mem).2.2.2.1
    omega
  have ripe : done f (left t js) = left t js := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (all a (left_mem.mp ha).1)
  rw [renew,done_add,notYet,ripe,List.nil_append]

/-! The predicate for assigning a consecutive block can be composed
    over successively locked groups with different prior barriers. -/
def Allowed (m : Model) (h : Log) (t : Nat) (a : Mark) :=
  Eligible m a ∧ a.issued=t ∧ ∀ b ∈ h, Ordered m b a

def Stamped (m : Model) (h : Log) (t : Nat) (z : Log) :=
  ∀ a ∈ z, Allowed m h t a

theorem Stamped.join {m : Model} {h z w : Log} {t : Nat}
    (a : Stamped m h t z) (b : Stamped m h t w) : Stamped m h t (z++w) := by
  intro f hf
  rcases List.mem_append.mp hf with hx|hy
  · exact a f hx
  · exact b f hy

theorem stamped_mint {m : Model} {h : Log} {t s : Nat} {ks : List Tag}
    (ok : Stamped m h t (Mint t s ks)) (nd : ks.Nodup) : More m h (Mint t s ks) := by
  constructor
  · constructor
    · exact fun a ha => (ok a ha).1
    · refine List.Pairwise.imp ?_ (mint_different nd)
      intro a b ne
      exact ⟨fun _ _ x y => False.elim (ne.2 x y),fun h => False.elim (ne.1 h)⟩
  · exact fun a ha b hb => (ok b hb).2.2 a ha

structure Pure (m : Model) (h : Log) (t cap : Nat) (keys : IDs) (js : Log) : Prop where
  tally : total (m.price t) keys = js.length
  separate : Distinct js
  member : ∀ a ∈ js, a.x ∈ keys ∧ a.height < m.price t a.x ∧ m.born a.x ≤ t
  earlier : ∀ a ∈ js, ∀ b ∈ h, tag b=tag a → b.tick ≤ a.tick
  guard : ∀ a ∈ js, ∀ b ∈ h, m.born a.x ≤ b.issued → b.tick<cap

theorem Pure.empty (m : Model) (h : Log) (t cap : Nat) :
    Pure m h t cap [] [] := by constructor <;> simp [Distinct]

theorem Pure.weaken {m : Model} {h js : Log} {t c d : Nat} {xs : IDs}
    (old : Pure m h t c xs js) (cd : c ≤ d) : Pure m h t d xs js :=
  {old with guard := fun a ha b hb h => Nat.lt_of_lt_of_le (old.guard a ha b hb h) cd}

theorem Pure.join {m : Model} {h js ks : Log} {t c : Nat} {xs ys : IDs}
    (a : Pure m h t c xs js) (b : Pure m h t c ys ks) (nd : (xs++ys).Nodup) :
    Pure m h t c (xs++ys) (js++ks) := by
  constructor
  · rw [total_join,a.tally,b.tally,List.length_append]
  · unfold Distinct
    rw [List.map_append]
    refine List.pairwise_append.mpr ⟨a.separate,b.separate,?_⟩
    intro i hi j hj eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact (List.pairwise_append.mp nd).2.2 _ (a.member _ hu).1 _ (b.member _ hv).1
      (congrArg Prod.fst eq)
  · intro z hz
    rcases List.mem_append.mp hz with la|lb
    · exact ⟨List.mem_append_left _ (a.member z la).1,(a.member z la).2⟩
    · exact ⟨List.mem_append_right _ (b.member z lb).1,(b.member z lb).2⟩
  · intro z hz
    rcases List.mem_append.mp hz with la|lb
    · exact a.earlier z la
    · exact b.earlier z lb
  · intro z hz
    rcases List.mem_append.mp hz with la|lb
    · exact a.guard z la
    · exact b.guard z lb

theorem Pure.stamped {m : Model} {h js : Log} {t c : Nat} {xs : IDs}
    (old : Pure m h t c xs js) (time : t ≤ c) (stop : t<m.horizon) :
    Stamped m h t (issue t c js) := by
  have dist : ((done t js).map tag).Nodup :=
    (List.pairwise_append.mp
      (show ((done t js).map tag ++ (left t js).map tag).Nodup by
        rw [← List.map_append]
        exact ((List.filter_append_perm (expired t) js).map tag).symm.nodup old.separate)).1
  have ok : ∀ k ∈ (done t js).map tag, Open m h t c k := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    obtain ⟨mem,doneAt⟩ := done_mem.mp ha
    obtain ⟨_,weight,born⟩ := old.member a mem
    exact ⟨born,weight,fun b hb eq => Nat.lt_of_le_of_lt (old.earlier a mem b hb eq) doneAt,
      old.guard a mem⟩
  have laws := mint_more stop time dist ok
  intro a ha
  exact ⟨laws.valid.1 a ha,(mint_mem ha).2.1,fun b hb => laws.order b hb a ha⟩

theorem Pure.replace {m : Model} {h js : Log} {t cap s : Nat} {xs : IDs}
    (old : Pure m h t cap xs js) (ts : t ≤ s) :
    Pure m h t cap xs (renew t s js) := by
  have key : ∀ a ∈ renew t s js, ∃ b ∈ js, tag b=tag a ∧ b.tick≤a.tick := by
    intro a ha
    rcases List.mem_append.mp ha with stamp|prior
    · obtain ⟨k,_,_,lo,_⟩ := mint_mem stamp
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp k
      obtain ⟨src,past⟩ := done_mem.mp hb
      exact ⟨b,src,eq,by omega⟩
    · exact ⟨a,(left_mem.mp prior).1,rfl,Nat.le_refl _⟩
  constructor
  · rw [renew_length,old.tally]
  · exact distinct_renew old.separate
  · intro a ha
    obtain ⟨b,hb,hk,_⟩ := key a ha
    have eq : b.x=a.x := congrArg Prod.fst hk
    have rank : b.height=a.height := congrArg Prod.snd hk
    rw [← eq,← rank]
    exact old.member b hb
  · intro a ha z hz eq
    obtain ⟨b,hb,hk,le⟩ := key a ha
    exact Nat.le_trans (old.earlier b hb z hz (eq.trans hk.symm)) le
  · intro a ha z hz born
    obtain ⟨b,hb,hk,_⟩ := key a ha
    have eq : b.x=a.x := congrArg Prod.fst hk
    exact old.guard b hb z hz (eq.symm ▸ born)

#print axioms Room.renewed
#print axioms ready_at
#print axioms Pure.join
#print axioms Pure.stamped
#print axioms Pure.replace
end Ticket.Threshold
