import TrimSave
import RoundGrid

namespace Ticket.Threshold.Changing
open Machine Machine.Raw

variable {p : Path.Input} {q : Nat} {ins : Nat → IDs} {f : Nat → Nat}

theorem initial_window (nz : 0<q) (live : ∃ x, p.born x < p.steps) :
    ∃ a b, Window (p.grid q nz) a b ∧ Saving.reserve a b 0=q := by
  obtain ⟨i,hi,⟨x,hx⟩,low⟩ := Saving.earliest p.born p.steps live
  refine ⟨i*q,(i+1)*q,⟨⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) nz,
    Nat.mul_le_mul_right q hi,⟨x,congrArg (·*q) hx⟩,?_⟩,?_⟩,?_⟩
  · intro y hy
    have lt : p.born y < i+1 := Nat.lt_of_mul_lt_mul_right hy
    exact congrArg (·*q) (Nat.le_antisymm (Nat.le_of_lt_succ lt) (low y))
  · intro t lo up
    have both : ∀ j, i*q≤j → j<(i+1)*q → j/q=i := by
      intro j less more
      have gt := (Nat.le_div_iff_mul_le nz).mpr less
      have lt := (Nat.div_lt_iff_lt_mul nz).mpr more
      omega
    change p.price ((t+1)/q)=p.price (t/q)
    rw [both (t+1) (by omega) up,both t lo (by omega)]
  · rw [Saving.reserve,Nat.succ_mul]
    omega

theorem column_saving (nz : 0<q) (feed : Batches p ins) (pos : Positive (p.grid q nz))
    (low : Floor (p.grid q nz) f) (live : ∃ x, p.born x < p.steps)
    {cols : List Column} (comp : Cover (p.grid q nz) cols) :
    let m := p.grid q nz
    let out := Path.sample q p.steps (drive m.price (expand q ins) 0 [] (p.steps*q))
    let deposits := placed m (expand q ins) 0 (p.steps*q)
    let final := placed (floor_model m f) (expand q ins) 0 (p.steps*q)
    score p q out + final + q ≤ deposits + 3*cost m cols ∧
    Path.build p out + final + q ≤ deposits + 2*cost m cols := by
  let m := p.grid q nz
  let cs := drive m.price (expand q ins) 0 [] (p.steps*q)
  obtain ⟨a,b,window,gain⟩ := initial_window nz live
  obtain ⟨complete,down,log,usable,whole,mat⟩ :=
    save_run (n:=p.steps*q) (ps:=[]) (h:=[]) window low (grid_input nz feed)
      pos (expanded_silent q _) (fun _ => Inv.start m) (by simp [Group])
      (fun _ => Or.inl rfl) (by simp [Path.Input.grid])
  have legal : Path.Legal m 1 cs := ⟨by decide,by simp [cs,m,Path.Input.grid],complete⟩
  have contracts := contracts_intra down
  obtain ⟨_,build,_⟩ := Path.sample_bound legal contracts
  have lower := group_bound usable comp
  have invoice := Path.sample_total legal contracts
  have empty : bank (p.grid q nz) f b 0 (cut (p.grid q nz |>.price 0) []) = 0 := by
    simp [bank,liquid,extra,cut,reserve]
  change Path.total (p.grid q nz) 1 cs + _ + _ + _ + _ ≤ _ at whole mat
  rw [Path.total_ticks] at mat
  simp only [empty,gain,fs_nil,rent_nil,ids_nil,total_nil,List.length_nil] at whole mat
  change score p q (Path.sample q p.steps cs) + _ + _ ≤ _ ∧
    Path.build p (Path.sample q p.steps cs) + _ + _ ≤ _
  unfold score
  unfold cs m at mat whole invoice build ⊢
  omega

#print axioms initial_window
#print axioms column_saving
end Ticket.Threshold.Changing
