import Magnify

/-! Within one coarse tick, positive files sleep. A zero archive may
renew at every fine tick. Its contents and position stay fixed, and its
deadline catches up exactly at the next coarse boundary. -/
namespace Ticket.Machine.Scale

def Quiet (u : Nat) (bs : List Bank) :=
  ∀ b ∈ bs, u ≤ b.root.due ∧ ∀ f ∈ b.rest, u ≤ f.due

theorem quiet_state {m : Model} {s : Clocks} {t : Nat} {bs : List Bank}
    (st : State m s t bs) : Quiet t bs := by
  intro b hb
  have h := st.valid b hb
  exact ⟨h.endOk,fun f hf => (h.ext f hf).2.2.2.2⟩

theorem quiet_plan {m : Model} {s : Clocks} {t : Nat} {a : Harvest}
    (p : Plan m s t a) : Quiet (t+1) a.idle := by
  intro b hb
  exact (p.asleep b hb).2

theorem quiet_map (k : Nat) {t : Nat} {bs : List Bank} (q : Quiet t bs) :
    Quiet (t*k) (bs.map (bank k)) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨root,rest⟩ := q c hc
  refine ⟨Nat.mul_le_mul_right k root,?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact Nat.mul_le_mul_right k (rest g hg)

theorem quiet_take {u t : Nat} {bs : List Bank} (q : Quiet u bs) (inside : t < u) :
    takeAll t [] bs = ⟨[],0,[],0,t,[],bs⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨root,rest⟩ := q b (by simp)
    have notdue : ¬ b.root.due ≤ t := by omega
    have asleep : mature t b.rest = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro f hf
      have late := rest f hf
      simp [ripe,show ¬ f.due ≤ t by omega]
    have tail : Quiet u bs := fun c hc => q c (List.mem_cons_of_mem _ hc)
    rw [takeAll,Harvest.wake,if_neg notdue,if_pos asleep,ih tail]
    simp [Harvest.plus]

def archive (t : Nat) (xs : IDs) (bs : List Bank) : List Bank :=
  if xs = [] then bs else ⟨⟨xs,0,t⟩,collect [],[]⟩::bs

theorem archive_scale (k t : Nat) (xs : IDs) (bs : List Bank) :
    (archive t xs bs).map (bank k) = archive (t*k) xs (bs.map (bank k)) := by
  by_cases empty : xs = []
  · simp [empty,archive]
  · simp [empty,archive,bank,chunk,collect,mass,latest]

theorem archive_cover (t u : Nat) (xs : IDs) (bs : List Bank) :
    cover (archive t xs bs) = cover (archive u xs bs) := by
  by_cases empty : xs = []
  · simp [empty,archive]
  · simp [archive,empty,cover,Bank.main]

theorem zero_output {a : Harvest} {p : Nat → Nat} (t : Nat)
    (zero : a.limit p = 0) :
    a.output p t = archive (t+1) (a.out ++ a.held) a.idle := by
  simp [Harvest.output,Harvest.root,Harvest.finish,assemble,zero,archive]

theorem renew {u t : Nat} {bs : List Bank} {p : Nat → Nat} {xs : IDs}
    (q : Quiet u bs) (inside : t < u) (empty : total p xs = 0) :
    execute t p [] (archive t xs bs) = archive (t+1) xs bs := by
  have take : takeAll t [] (archive t xs bs) = ⟨xs,0,[],0,t,[],bs⟩ := by
    by_cases nil : xs = []
    · subst xs
      exact quiet_take q inside
    · rw [archive,if_neg nil,takeAll,quiet_take q inside]
      simp [Harvest.wake,Harvest.plus,Bank.files,Bank.main,collect,mass]
  rw [execute,take]
  simp [Harvest.output,Harvest.root,Harvest.finish,Harvest.limit,Harvest.weight,empty,assemble,archive]

theorem quiet_run {u n : Nat} {bs : List Bank} {p : Nat → Nat → Nat}
    {ins : Nat → IDs} {xs : IDs} (q : Quiet (u+n) bs)
    (quiet : ∀ j, u ≤ j → j < u+n → ins j = [] ∧ total (p j) xs = 0) (r : Nat) :
    run p ins u (archive u xs bs) (n+r) =
      List.replicate n (cover (archive (u+n) xs bs)) ++
        run p ins (u+n) (archive (u+n) xs bs) r := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    obtain ⟨fresh,zero⟩ := quiet u (by omega) (by omega)
    have step := renew q (show u < u+n.succ by omega) zero
    have time : u+n.succ = u+1+n := by omega
    rw [Nat.succ_add,run,fresh,step,List.replicate_succ,List.cons_append,time]
    rw [time] at q
    rw [archive_cover (u+1) (u+1+n) xs bs]
    exact congrArg (List.cons _) (ih q (fun j lo hi => quiet j (by omega) (by omega)))

theorem block_shape {k : Nat} (pos : 0 < k) {m : Model} {s : Clocks} {t : Nat}
    {bs : List Bank} {xs : IDs} (st : State m s t bs)
    (arrival : Arrival m t xs) (inside : t < m.horizon) :
    ∃ zs rest, Quiet ((t+1)*k) rest ∧ total (price k (m.price t)) zs = 0 ∧
      execute (t*k) (price k (m.price t)) xs (bs.map (bank k)) = archive (t*k+1) zs rest ∧
      (advance m t xs bs).map (bank k) = archive ((t+1)*k) zs rest := by
  let a := takeAll t xs bs
  have plan : Plan m s t a := st.plan arrival
  rw [execute,take_scale pos]
  by_cases zero : a.limit (m.price t) = 0
  · have none : a.carry = 0 := by unfold Harvest.limit at zero; omega
    have held := (plan.none none).2
    have amount : total (m.price t) a.out = 0 := by
      unfold Harvest.limit Harvest.weight at zero
      omega
    have free : (harvest k a).limit (price k (m.price t)) = 0 := by
      rw [limit_scale,zero,Nat.zero_mul]
    refine ⟨a.out ++ a.held,a.idle.map (bank k),quiet_map k (quiet_plan plan),?_,?_,?_⟩
    · rw [held,List.append_nil,sum_scale,amount,Nat.zero_mul]
    · exact zero_output _ free
    · change (a.output (m.price t) t).map (bank k) = _
      rw [zero_output _ zero,archive_scale]
  · have q := quiet_map k (quiet_state (one_tick st arrival inside).next)
    exact ⟨[],_,q,rfl,positive_scale pos a _ t zero,rfl⟩

end Ticket.Machine.Scale

