import TrimHeads

namespace Ticket.Threshold.Heads
open Machine Machine.Raw Dyadic Changing LSM

variable {xs : List IDs} {k : Schema} {i : Nat} {obs : Answers} {s : State}

theorem Sync.next (ok : Sync k xs obs i s) (ord : LSM.Ordered k xs) (u : valid xs) (hi : i<xs.length) :
    let z := step k i s xs[i] (obs i)
    let V := Pieces.view (Pieces.ctx xs (masked k xs obs) (i+1))
    Sync k xs obs (i+1) z.2 ∧ z.1=Descriptor.action k (arrived xs i) s.files xs[i] V ∧
      z.2.files=Descriptor.next k (arrived xs i) s.files V ∧ z.2.cache.prices.size=z.2.dir.size := by
  let dir := Current.update k s.dir xs[i]
  let cache := Current.refresh dir s.cache i (arrived xs i) (obs i)
  let frame := Pieces.view (Pieces.ctx xs (masked k xs obs) (i+1))
  have more : (xs.take i).flatten ++ xs[i]=arrived xs i := by
    rw [arrived,List.take_succ_eq_append_getElem hi,List.flatten_append]
    simp
  have directory : Current.Valid k (arrived xs i) dir := by
    rw [← more]
    exact ok.dir.update xs[i]
  have sub := arrived_sub xs i
  have localRow : ∀ x ∈ Current.ids dir, obs i x=masked k xs obs i x :=
    fun x hx => (if_pos (directory.selected hx)).symm
  obtain ⟨full,small,ready⟩ := ok.cache
  let nxt := Cached.refresh full i (arrived xs i) (masked k xs obs i)
  have nextReady : Cached.Ready xs (masked k xs obs) nxt (i+1) := Cached.ready_next ready
  have compact : Current.Compact k (arrived xs i) cache nxt := by
    unfold cache
    rw [Current.refresh_local localRow]
    rw [← more] at directory sub
    unfold nxt
    rw [← more]
    exact small.next directory ord sub _ _
  have value := amount_eq compact nextReady
  have present : Current.Complete k (arrived xs i) cache.prices :=
    Current.refresh_iff directory ord sub _ _ _
  have old : Current.Inside s.files (arrived xs i) := by
    rw [← more]
    exact fun d h _ hx => List.mem_append_left _ (ok.files d h hx)
  have added : xs[i] ⊆ arrived xs i := by
    rw [← more]
    exact fun _ hx => List.mem_append_right _ hx
  have subset : ∀ H ∈ frame, H ⊆ arrived xs i := visible u _ hi
  have chosen := present.plan old added subset
  have num : s.count+xs[i].length = (arrived xs i).length := by
    rw [ok.size,← more,List.length_append]
  have width : cache.width=den xs i := rfl
  have pools : Pieces.move (if i=0 then cache.width else s.cache.width) cache.width i
      (amount cache) s.pools xs[i] = Pieces.ctx xs (masked k xs obs) (i+1) := by
    rw [width,previous ok,value,ok.pools,Pieces.ctx,Raw.get,List.getElem?_eq_getElem hi]
    rfl
  have result : step k i s xs[i] (obs i) =
      (Descriptor.action k (arrived xs i) s.files xs[i] frame,
        (⟨(arrived xs i).length,dir,cache,Pieces.ctx xs (masked k xs obs) (i+1),
          Descriptor.next k (arrived xs i) s.files frame⟩ : State)) := by
    simp only [step,respond,num,fresh_eq]
    change ((Current.plan cache.prices s.files xs[i] (Pieces.view _)).2,_) = _
    rw [pools,chosen]
  rw [result]
  refine ⟨⟨rfl,directory,⟨nxt,compact,nextReady⟩,rfl,?_⟩,rfl,rfl,Current.refresh_size directory _ _ _⟩
  intro d hd
  obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hd
  rw [Descriptor.next_members]
  exact subset _ hH

theorem implements (ok : Sync k xs obs i s) (ord : LSM.Ordered k xs) (u : valid xs)
    {bs : List IDs} (eq : xs.drop i=bs) :
    feed k obs i s bs=Descriptor.compileFrom k (xs.take i).flatten s.files bs
      (Pieces.feed xs (masked k xs obs) i (Pieces.ctx xs (masked k xs obs) i) bs) := by
  induction bs generalizing i s with
  | nil => rfl
  | cons b bs ih =>
    have hi : i<xs.length := by
      have h := congrArg List.length eq
      rw [List.length_drop,List.length_cons] at h
      omega
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at eq
    obtain ⟨rfl,tail⟩ := eq
    have more : (xs.take i).flatten ++ xs[i]=arrived xs i := by
      rw [arrived,List.take_succ_eq_append_getElem hi,List.flatten_append]
      simp
    have moved : Pieces.step xs (masked k xs obs) i
        (Pieces.ctx xs (masked k xs obs) i) xs[i] = Pieces.ctx xs (masked k xs obs) (i+1) := by
      rw [Pieces.ctx,Raw.get,List.getElem?_eq_getElem hi]
      rfl
    obtain ⟨next,action,files,_⟩ := ok.next ord u hi
    rw [feed,Pieces.feed,Descriptor.compileFrom,moved,more,action,ih next tail,files]
    rfl

theorem run_eq (ord : LSM.Ordered k xs) (u : valid xs) (obs : Answers) :
    run k xs obs=Pieces.tasks k xs obs := by
  rw [Pieces.tasks_eq u,Pieces.shadow_eq k u,← Pieces.stream_eq u]
  exact implements (start k xs obs) ord u (List.drop_zero (l:=xs))

#print axioms Sync.next
#print axioms implements
#print axioms run_eq
end Ticket.Threshold.Heads
