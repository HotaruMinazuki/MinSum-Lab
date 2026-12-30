import TrimSlack

namespace Ticket.Threshold.Changing
open Machine Machine.Raw

variable {xs : List IDs} {p r : Nat → Nat → Nat} {q : Nat}
  {err : Nat → Nat} {f : Nat → Nat}

abbrev deposits (xs : List IDs) (p : Nat → Nat → Nat) (fall : Falling xs p)
    (q : Nat) (nz : 0<q) :=
  placed ((dynamic xs p fall).grid q nz) (expand q (Raw.get xs)) 0 (xs.length*q)

theorem birth_error (nz : 0<q) (u : valid xs) (fall : Falling xs p) (down : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    {i n : Nat} (stop : i+n ≤ xs.length) :
    placed ((dynamic xs p fall).grid q nz) (expand q (Raw.get xs)) (i*q) (n*q) ≤
    placed ((dynamic xs r down).grid q nz) (expand q (Raw.get xs)) (i*q) (n*q) +
      Fuse.debit xs err i n := by
  induction n generalizing i with
  | zero => simp [placed]
  | succ n ih =>
    have hi : i<xs.length := by omega
    have sub : Raw.get xs i ⊆ arrived xs i := by
      intro x hx
      exact (in_universe hi).mpr (Nat.le_of_eq ((at_birth u hi x).mp hx))
    have nd : (Raw.get xs i).Nodup := by
      apply contents_unique
      intro x
      rw [arrival_count u hi]
      split <;> omega
    have count : (Raw.get xs i).length ≤ (arrived xs i).length :=
      capacity id _ _ (fun _ h => sub h) nd
    have sum (ys : IDs) (mem : ys ⊆ arrived xs i) :
        total (p i) ys ≤ total (r i) ys + ys.length*err i := by
      induction ys with
      | nil => simp
      | cons x ys later =>
        have one := step i hi x (mem List.mem_cons_self)
        have tail := later (fun _ h => mem (List.mem_cons_of_mem _ h))
        rw [total_cons,total_cons,List.length_cons,Nat.succ_mul]
        omega
    have now := sum _ sub
    have size := Nat.mul_le_mul_right (err i) count
    have tail := ih (i:=i+1) (by omega)
    rw [block,block,Fuse.debit_succ]
    simp only [dynamic] at tail ⊢
    omega

theorem cost_error (nz : 0<q) (u : valid xs) (fall : Falling xs p) (down : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i) :
    deposits xs p fall q nz ≤ deposits xs r down q nz + Fuse.debit xs err 0 xs.length := by
  have bound := birth_error nz u fall down step (i:=0) (n:=xs.length) (by simp)
  rw [Nat.zero_mul] at bound
  exact bound

theorem zero_charge (m : Model) (t n : Nat) :
    Path.totalFrom m 1 t [] (List.replicate n []) = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Path.totalFrom,ih,Path.charge,Path.New]

theorem no_input (nz : 0<q) (u : valid xs) (pos : Active xs p) (fall : Falling xs p)
    (none : ¬∃ x, birth xs x < xs.length) :
    score (dynamic xs p fall) q (online xs p q) = 0 := by
  let a := dynamic xs p fall
  let m := a.grid q nz
  let cs := drive m.price (expand q (Raw.get xs)) 0 [] (xs.length*q)
  have feed := grid_input nz (dynamic_batches (fall:=fall) u)
  obtain ⟨complete,down,_⟩ := run_bill (n:=xs.length*q) (ps:=[]) (h:=[]) feed
    (grid_active nz pos fall) (expanded_silent q _) (fun _ => Inv.start m)
    (by simp [Group]) (by simp [Path.Input.grid,dynamic])
  have legal : Path.Legal m 1 cs := ⟨by decide,by simp [cs,m,a,Path.Input.grid,dynamic],complete⟩
  have invoice := Path.sample_total legal (contracts_intra down)
  have still : cs = List.replicate (xs.length*q) [] := by
    have no : ∀ j, 0≤j → j<0+xs.length*q →
        expand q (Raw.get xs) j=[] ∧ cut (m.price j) []=[] := by
      intro j _ hj
      refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_,rfl⟩
      intro x hx
      have limit : j<xs.length*q := by omega
      have hit : birth xs x*q=j := (feed _ limit).here hx
      exact none ⟨x,Nat.lt_of_mul_lt_mul_right (hit ▸ limit)⟩
    have eq := quiet_drive (ps:=[]) (by simp [Dilate.Quiet]) no 0
    simpa [drive,cs,output] using eq
  change score a q (Path.sample q a.steps cs) ≤ Path.total m 1 cs at invoice
  have zero : Path.total m 1 cs=0 := by rw [still]; exact zero_charge _ _ _
  exact Nat.eq_zero_of_le_zero (Nat.le_trans invoice (Nat.le_of_eq zero))

#print axioms cost_error
#print axioms no_input
end Ticket.Threshold.Changing
