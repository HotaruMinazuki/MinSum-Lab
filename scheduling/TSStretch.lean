import TSScale

namespace Ticket.Threshold.Dilate
open Machine

variable {k : Nat}

def store (k : Nat) (s : Store) : Store := ⟨s.pools.map (pool k),s.pending⟩

@[simp] theorem frame_store (k : Nat) (s : Store) :
    (store k s).frame=s.frame := by
  simp only [Store.frame,Store.parts,store,files]
  split
  · exact out_map k _
  · change s.pending :: output _=s.pending :: output _
    rw [out_map]

theorem label_map (pos : 0<k) (x : Box) (zs : IDs) (b : Box) :
    label (box k x) zs (box k b)=box k (label x zs b) := by
  simp only [label,box_inj pos]
  split <;> rfl

theorem sealing_map (pos : 0<k) (x : Box) (zs : IDs) (ps : List Pool) :
    sealing (box k x) zs (ps.map (pool k))=(sealing x zs ps).map (pool k) := by
  simp only [sealing,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,amend,root,rest,label_map pos,List.map_map]
  simp [pool,Function.comp_def,label_map pos]

theorem host_map (pos : 0<k) (prev : Path.Frame) (t b : Nat) (z : Out) :
    host prev (t*k) (b*k) (result k z)=(host prev t b z).map (box k) := by
  simp only [host,result,files,List.find?_map,Function.comp_def,phi_map,keys,js,
    log_length,← Nat.mul_assoc,← Nat.add_mul,Nat.mul_le_mul_right_iff pos]
  cases (fs z.pools).find? (fun f => !decide (Path.Seen f.ids prev)) <;> rfl

theorem affix_map (pos : 0<k) (prev : Path.Frame) (t b : Nat) (z : Out) (zs : IDs) :
    affix prev (t*k) (b*k) (result k z) zs=(affix prev t b z zs).map (pool k) := by
  simp only [affix,host_map pos]
  split
  · rfl
  · cases host prev t b z with
    | none => rfl
    | some f => exact sealing_map pos _ _ _

theorem settle_map (pos : 0<k) (s : Store) (t : Nat) (zs : IDs) (z : Out) :
    (settle (store k s) (t*k) zs (result k z)).store=
      store k (settle s t zs z).store := by
  have marks : (result k z).marks=[] ↔ z.marks=[] := log_nil pos _
  have bank : (store k s).bank (t*k) = s.bank t*k := phi_map k t _
  simp only [settle,marks,bank,frame_store,affix_map pos]
  split <;> rfl

theorem advance_map (pos : 0<k) (w : Nat → Nat) (t : Nat) (xs : IDs) (s : Store) :
    (advance (Scale.price k w) (t*k) xs (store k s)).store =
      store k (advance w t xs s).store := by
  have free : total (Scale.price k w) xs=0 ↔ total w xs=0 := by
    simp [Scale.sum_scale,Nat.mul_eq_zero,Nat.ne_of_gt pos]
  have jobs : entering (Scale.price k w) xs=entering w xs := by simp [entering,free]
  have wait : deferred (Scale.price k w) xs (store k s).pending=
      deferred w xs s.pending := by simp [deferred,free,store]
  have pools : (store k s).pools=s.pools.map (pool k) := rfl
  simp only [advance,jobs,wait,pools,execute_map pos,settle_map pos]

theorem idle_store {s : Store} {t : Nat} (w : Nat → Nat)
    (quiet : Quiet (t+1) s.pools) :
    (advance w t [] s).store=s := by
  simp [advance,entering,deferred,idle _ quiet,settle]

#print axioms host_map
#print axioms advance_map
#print axioms idle_store
end Ticket.Threshold.Dilate
