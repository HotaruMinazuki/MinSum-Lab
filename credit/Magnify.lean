import Run

/-! Exact covariance of the controller's file operations under a
positive integer change of monetary and temporal units.  The one-tick
zero archive is treated separately by the block simulation in Scale. -/
namespace Ticket.Machine.Scale

def chunk (k : Nat) (f : Chunk) : Chunk := ⟨f.xs, f.mass*k, f.due*k⟩
def bank (k : Nat) (b : Bank) : Bank :=
  ⟨chunk k b.root,chunk k b.pre,b.rest.map (chunk k)⟩
def harvest (k : Nat) (a : Harvest) : Harvest :=
  ⟨a.out,a.old*k,a.held,a.carry*k,a.start*k,a.pool.map (chunk k),a.idle.map (bank k)⟩
def price (k : Nat) (p : Nat → Nat) (x : Nat) := p x*k

theorem max_scale (k x y : Nat) : max (x*k) (y*k) = max x y*k := by
  rcases Nat.le_total x y with h|h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_right k h)]
  · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.mul_le_mul_right k h)]

theorem sum_scale (k : Nat) (p : Nat → Nat) (xs : IDs) :
    total (price k p) xs = total p xs*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons,ih,total_cons,Nat.add_mul]; rfl

theorem mass_scale (k : Nat) (fs : List Chunk) :
    mass (fs.map (chunk k)) = mass fs*k := by
  unfold mass
  induction fs with
  | nil => simp
  | cons f fs ih => rw [List.map_cons,total_cons,ih,total_cons,Nat.add_mul]; rfl

theorem contents_scale (k : Nat) (fs : List Chunk) :
    contents (fs.map (chunk k)) = contents fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.map_cons,contents_cons,ih]; rfl

theorem main_scale (k : Nat) (b : Bank) :
    (bank k b).main = chunk k b.main := by
  simp [bank,chunk,Bank.main,Nat.add_mul]

theorem bank_files (k : Nat) (b : Bank) :
    (bank k b).files = b.files.map (chunk k) := by
  rw [Bank.files,main_scale,Bank.files,List.map_cons]
  rfl

theorem files_scale (k : Nat) (bs : List Bank) :
    files (bs.map (bank k)) = (files bs).map (chunk k) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,files_cons,main_scale,ih,files_cons,List.map_cons,
      List.map_append]; rfl

theorem cover_scale (k : Nat) (bs : List Bank) :
    cover (bs.map (bank k)) = cover bs := by
  rw [cover,files_scale,List.map_map]
  rfl

theorem latest_scale (k : Nat) (fs : List Chunk) :
    latest (fs.map (chunk k)) = latest fs*k := by
  induction fs with
  | nil => simp [latest]
  | cons f fs ih =>
    rw [List.map_cons,latest,ih,latest]
    exact max_scale k f.due _

theorem collect_scale (k : Nat) (fs : List Chunk) :
    collect (fs.map (chunk k)) = chunk k (collect fs) := by
  rw [collect,contents_scale,mass_scale,latest_scale]
  rfl

theorem plus_scale (k : Nat) (a b : Harvest) :
    (harvest k a).plus (harvest k b) = harvest k (a.plus b) := by
  simp [harvest,Harvest.plus,Nat.add_mul,max_scale]

variable {k : Nat}

theorem ripe_scale (pos : 0 < k) (t : Nat) (f : Chunk) :
    ripe (t*k) (chunk k f) = ripe t f := by
  simp [ripe,chunk,Nat.mul_le_mul_right_iff pos]

theorem early_scale (pos : 0 < k) (t : Nat) (b : Bank) :
    early (t*k) (bank k b) = early t b := by
  simp [early,bank,chunk,Nat.mul_le_mul_right_iff pos]

theorem mature_scale (pos : 0 < k) (t : Nat) (fs : List Chunk) :
    mature (t*k) (fs.map (chunk k)) = (mature t fs).map (chunk k) := by
  rw [mature,List.filter_map,show ripe (t*k) ∘ chunk k = ripe t from funext (ripe_scale pos t)]
  rfl

theorem later_scale (pos : 0 < k) (t : Nat) (fs : List Chunk) :
    later (t*k) (fs.map (chunk k)) = (later t fs).map (chunk k) := by
  rw [later,List.filter_map]
  simp [later,Function.comp_def,ripe_scale pos]

theorem takeIn_scale (pos : 0 < k) (t : Nat) (bs : List Bank) :
    takeIn (t*k) (bs.map (bank k)) = (takeIn t bs).map (bank k) := by
  rw [takeIn,List.filter_map,show early (t*k) ∘ bank k = early t from funext (early_scale pos t)]
  rfl

theorem leave_scale (pos : 0 < k) (t : Nat) (bs : List Bank) :
    leave (t*k) (bs.map (bank k)) = (leave t bs).map (bank k) := by
  rw [leave,List.filter_map]
  simp [leave,Function.comp_def,early_scale pos]

theorem wake_scale (pos : 0 < k) (t : Nat) (b : Bank) :
    Harvest.wake (t*k) (bank k b) = harvest k (Harvest.wake t b) := by
  have eq : (bank k b).root.due ≤ t*k ↔ b.root.due ≤ t := Nat.mul_le_mul_right_iff pos
  have rest : (bank k b).rest = b.rest.map (chunk k) := rfl
  simp only [Harvest.wake,eq,rest,mature_scale pos,later_scale pos,
    List.map_eq_nil_iff,bank_files,contents_scale,mass_scale]
  by_cases asleep : b.root.due ≤ t
  · simp [asleep,harvest]
  by_cases empty : mature t b.rest = []
  · simp [asleep,empty,harvest]
  · simp [asleep,empty,harvest,bank,chunk,Nat.add_mul]

theorem take_scale (pos : 0 < k) (t : Nat) (xs : IDs) (bs : List Bank) :
    takeAll (t*k) xs (bs.map (bank k)) = harvest k (takeAll t xs bs) := by
  induction bs with
  | nil => simp [takeAll,harvest]
  | cons b bs ih => rw [List.map_cons,takeAll,wake_scale pos,ih,plus_scale,takeAll]

theorem key_scale (pos : 0 < k) (f g : Chunk) :
    key (chunk k f) (chunk k g) = key f g := by
  simp [key,chunk,lowID,Nat.mul_lt_mul_right pos,Nat.mul_right_cancel_iff pos]

theorem ranked_scale (pos : 0 < k) (fs : List Chunk) :
    ranked (fs.map (chunk k)) = (ranked fs).map (chunk k) :=
  (List.map_mergeSort (fun f _ g _ => (key_scale pos f g).symm)).symm

theorem pack_scale (pos : 0 < k) (fs : List Chunk) (budget : Nat) :
    pack (fs.map (chunk k)) (budget*k) =
      ((pack fs budget).1.map (chunk k),(pack fs budget).2.map (chunk k)) := by
  induction fs generalizing budget with
  | nil => rfl
  | cons f fs ih =>
    have eq : (chunk k f).mass < budget*k ↔ f.mass < budget := Nat.mul_lt_mul_right pos
    have mass : (chunk k f).mass = f.mass*k := rfl
    rw [List.map_cons,pack,pack]
    simp only [eq]
    by_cases fit : f.mass < budget
    · simp only [if_pos fit,mass,← Nat.sub_mul,ih,List.map_cons]
    · simp only [if_neg fit,List.map_cons,List.map_nil]

theorem assemble_scale (pos : 0 < k) (root : Chunk) (fs : List Chunk) (bs : List Bank) :
    assemble (chunk k root) (fs.map (chunk k)) (bs.map (bank k)) =
      (assemble root fs bs).map (bank k) := by
  have eq : (chunk k root).mass = 0 ↔ root.mass = 0 := by
    simp [chunk,Nat.mul_eq_zero,Nat.ne_of_gt pos]
  have due : (chunk k root).due = root.due*k := rfl
  have size : (chunk k root).mass = root.mass*k := rfl
  have ids : (chunk k root).xs = root.xs := rfl
  simp only [assemble,eq,due,ids,takeIn_scale pos,files_scale,← List.map_append,
    ranked_scale pos,leave_scale pos]
  by_cases null : root.mass = 0
  · by_cases empty : root.xs = []
    · simp only [null,if_true,empty]
    · simp [null,empty,bank,chunk,collect,mass,latest]
  · simp only [if_neg null,size,pack_scale pos,collect_scale,List.map_cons]
    rfl

theorem weight_scale (k : Nat) (a : Harvest) (p : Nat → Nat) :
    (harvest k a).weight (price k p) = a.weight p*k := sum_scale k p a.out

theorem limit_scale (k : Nat) (a : Harvest) (p : Nat → Nat) :
    (harvest k a).limit (price k p) = a.limit p*k := by
  rw [Harvest.limit,weight_scale,Harvest.limit,Nat.add_mul]
  rfl

theorem positive_scale (pos : 0 < k) (a : Harvest) (p : Nat → Nat) (t : Nat)
    (nonzero : a.limit p ≠ 0) :
    (harvest k a).output (price k p) (t*k) = (a.output p t).map (bank k) := by
  have scaled : a.limit p*k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero nonzero) pos)
  have r : (harvest k a).root (price k p) (t*k) = chunk k (a.root p t) := by
    simp only [Harvest.root,Harvest.finish,limit_scale,weight_scale,if_neg scaled,if_neg nonzero]
    simp [harvest,chunk,Nat.add_mul]
  rw [Harvest.output,r]
  exact assemble_scale pos (a.root p t) a.pool a.idle

end Ticket.Machine.Scale

