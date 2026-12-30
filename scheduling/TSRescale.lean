import TSDilate

namespace Ticket.Threshold.Dilate
open Machine

def box (k : Nat) (x : Box) : Box := ⟨x.ids,log k x.jobs,x.due*k⟩
def pool (k : Nat) (p : Pool) : Pool :=
  ⟨box k p.root,p.rest.map (box k),p.wake*k,p.bonus*k⟩
def state (k : Nat) (a : Site) : Site :=
  ⟨box k a.base,a.locked.map (box k),a.todo.map (box k),a.outer.map (pool k)⟩
def result (k : Nat) (z : Out) : Out := ⟨z.pools.map (pool k),log k z.marks⟩

variable {k : Nat}

@[simp] theorem due (k : Nat) (x : Box) : (box k x).due=x.due*k := rfl
@[simp] theorem keys (k : Nat) (x : Box) : (box k x).ids=x.ids := rfl
@[simp] theorem js (k : Nat) (x : Box) : (box k x).jobs=log k x.jobs := rfl
@[simp] theorem cap (k : Nat) (p : Pool) : (pool k p).cap=p.cap*k := rfl
@[simp] theorem trigger (k : Nat) (p : Pool) : (pool k p).wake=p.wake*k := rfl
@[simp] theorem root (k : Nat) (p : Pool) : (pool k p).root=box k p.root := rfl
@[simp] theorem rest (k : Nat) (p : Pool) : (pool k p).rest=p.rest.map (box k) := rfl

theorem unscale (pos : 0<k) {x y : Nat} : x*k=y*k ↔ x=y :=
  ⟨fun eq => Nat.mul_right_cancel pos eq, fun eq => congrArg (·*k) eq⟩

theorem box_inj (pos : 0<k) {x y : Box} : box k x=box k y ↔ x=y := by
  constructor
  · intro eq
    have parts : x.ids=y.ids ∧ log k x.jobs=log k y.jobs ∧ x.due*k=y.due*k := by
      simpa only [box,Box.mk.injEq] using eq
    cases x; cases y
    exact Box.mk.injEq _ _ _ _ _ _ |>.mpr
      ⟨parts.1,log_inj pos parts.2.1,(unscale pos).mp parts.2.2⟩
  · intro eq; rw [eq]

@[simp] theorem files (k : Nat) (ps : List Pool) :
    fs (ps.map (pool k))=(fs ps).map (box k) := by
  induction ps <;> simp [*]

@[simp] theorem jobs_map (k : Nat) (xs : List Box) :
    jobs (xs.map (box k))=log k (jobs xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,jobs_cons,js,ih,log_append]

@[simp] theorem ids_map (k : Nat) (xs : List Box) : ids (xs.map (box k))=ids xs := by
  induction xs <;> simp [*]

@[simp] theorem out_map (k : Nat) (xs : List Box) :
    output (xs.map (box k))=output xs := by
  simp [output,List.map_map,Function.comp_def]

@[simp] theorem rent_map (k t : Nat) (xs : List Box) :
    rent (t*k) (xs.map (box k))=rent t xs*k := by
  induction xs <;> simp [*,Nat.sub_mul,Nat.add_mul]

@[simp] theorem extras_map (k : Nat) (ps : List Pool) :
    extras (ps.map (pool k))=extras ps*k := by
  induction ps <;> simp [*,pool,Nat.add_mul]

@[simp] theorem phi_map (k t : Nat) (ps : List Pool) :
    phi (t*k) (ps.map (pool k))=phi t ps*k := by
  simp [phi,Nat.add_mul]

theorem rank_map (pos : 0<k) (xs : List Box) :
    rank (xs.map (box k))=(rank xs).map (box k) := by
  symm
  apply List.map_mergeSort
  intro x _ y _
  simp [boxLE,Nat.mul_le_mul_right_iff pos]

theorem order_map (pos : 0<k) (ps : List Pool) :
    order (ps.map (pool k))=(order ps).map (pool k) := by
  symm
  apply List.map_mergeSort
  intro p _ r _
  simp [poolLE,Nat.mul_le_mul_right_iff pos,Nat.mul_lt_mul_right pos,unscale pos]

theorem captured_map (pos : 0<k) (e : Nat) (ps : List Pool) :
    captured (e*k) (ps.map (pool k))=(captured e ps).map (pool k) := by
  simp [captured,List.filter_map,Function.comp_def,Nat.mul_le_mul_right_iff pos]

theorem free_map (pos : 0<k) (e : Nat) (ps : List Pool) :
    free (e*k) (ps.map (pool k))=(free e ps).map (pool k) := by
  simp [free,List.filter_map,Function.comp_def,Nat.mul_le_mul_right_iff pos]

theorem site_map (pos : 0<k) (t : Nat) (b : Box) (locked xs : List Box) (ps : List Pool) :
    site (t*k) (box k b) (locked.map (box k)) (xs.map (box k)) (ps.map (pool k)) =
      state k (site t b locked xs ps) := by
  simp only [site,due,jobs_map,done_log pos,log_length,← Nat.add_mul,
    captured_map pos,files,free_map pos,state,List.map_append]

theorem grow_map (pos : 0<k) (t : Nat) (a : Site) (x : Box) (tail : List Box) :
    (state k a).grow (t*k) (box k x) (tail.map (box k)) = state k (a.grow t x tail) := by
  rw [Site.grow,Site.grow,← site_map pos,List.map_append,List.map_singleton]
  rfl

theorem made_map (pos : 0<k) (t : Nat) (a : Site) :
    (state k a).made (t*k) = box k (a.made t) := by
  simp only [Site.made,state,ids_map,jobs_map,due,renew_log pos,Site.E,done_log pos,log_length,
    ← Nat.add_mul]
  rfl

theorem issued_map (pos : 0<k) (t : Nat) (a : Site) :
    (state k a).issued (t*k)=log k (a.issued t) := by
  simp only [Site.issued,state,due,jobs_map,issue_log pos]

theorem certain_map (pos : 0<k) (t : Nat) (a : Site) :
    (state k a).certain (t*k)=a.certain t*k := by
  simp only [Site.certain,state,rent_map,jobs_map,done_log pos,left_log pos,log_length,
    Nat.add_mul,Nat.sub_mul]

theorem finish_map (pos : 0<k) (t f : Nat) (a : Site) :
    (state k a).finish (t*k) (f*k)=result k (a.finish t f) := by
  have empty : (state k a).locked=[] ↔ a.locked=[] := List.map_eq_nil_iff
  simp only [Site.finish,empty,made_map pos,certain_map pos,issued_map pos]
  split <;> simp [state,pool,result,log]

theorem attach_map (pos : 0<k) (t : Nat) (a : Site) (p : Pool) (ps : List Pool) :
    (state k a).attach (t*k) (pool k p) (ps.map (pool k))=result k (a.attach t p ps) := by
  have empty : (state k a).locked=[] ↔ a.locked=[] := List.map_eq_nil_iff
  simp only [Site.attach,empty,made_map pos,issued_map pos,result,List.map_cons]
  split <;> simp [state,pool]

#print axioms box_inj
#print axioms rank_map
#print axioms finish_map
#print axioms attach_map
end Ticket.Threshold.Dilate
