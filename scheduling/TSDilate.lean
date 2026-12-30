import TSAll
import Scale

/-! Replace a service unit by k consecutive grid marks. Heights inside
    its slab run backwards, matching Machine.unitBlock on fresh input. -/
namespace Ticket.Threshold.Dilate
open Machine

def block (x offset : Nat) : Nat → List Tag
  | 0 => []
  | n+1 => (x,offset+n) :: block x offset n

def tags (k : Nat) (u : Tag) := block u.1 (u.2*k) k

def slab (k : Nat) (a : Mark) :=
  (Mint (a.issued*k) (a.tick*k) (tags k (tag a))).map (fun b => {b with zero:=a.zero})

def log (k : Nat) (js : Log) := js.flatMap (slab k)

variable {k : Nat}

theorem block_add (x offset a b : Nat) :
    block x offset (a+b)=block x (offset+a) b ++ block x offset a := by
  induction b with
  | zero => simp [block]
  | succ b ih => rw [← Nat.add_assoc,block,ih,block,List.cons_append,Nat.add_assoc offset]

@[simp] theorem block_length (x start n : Nat) : (block x start n).length=n := by
  induction n <;> simp [block, *]

@[simp] theorem tags_length (k : Nat) (u : Tag) : (tags k u).length=k := by simp [tags]

@[simp] theorem slab_length (k : Nat) (a : Mark) : (slab k a).length=k := by simp [slab]

@[simp] theorem log_length (k : Nat) (js : Log) : (log k js).length=js.length*k := by
  induction js with
  | nil => simp [log]
  | cons x xs ih =>
    change (slab k x ++ log k xs).length=_
    rw [List.length_append,slab_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

@[simp] theorem log_append (k : Nat) (xs ys : Log) :
    log k (xs++ys)=log k xs++log k ys := List.flatMap_append

theorem log_nil (pos : 0<k) (js : Log) : log k js=[] ↔ js=[] := by
  constructor
  · intro no
    have eq := log_length k js
    rw [no,List.length_nil] at eq
    exact List.eq_nil_of_length_eq_zero
      ((Nat.mul_eq_zero.mp eq.symm).resolve_right (Nat.ne_of_gt pos))
  · intro eq
    rw [eq]
    rfl

theorem slab_inj (pos : 0<k) {a b : Mark} (eq : slab k a=slab k b) : a=b := by
  cases k with
  | zero => contradiction
  | succ k =>
    have eq' := (List.cons.inj eq).1
    have hx := congrArg Mark.x eq'
    have x : a.x=b.x := hx
    have hz := congrArg Mark.zero eq'
    have z : a.zero=b.zero := hz
    have rank : a.height*(k+1)+k=b.height*(k+1)+k := congrArg Mark.height eq'
    have clock : a.tick*(k+1)=b.tick*(k+1) := congrArg Mark.tick eq'
    have birth : a.issued*(k+1)=b.issued*(k+1) := congrArg Mark.issued eq'
    have r := Nat.mul_right_cancel pos (Nat.add_right_cancel rank)
    have c := Nat.mul_right_cancel pos clock
    have e := Nat.mul_right_cancel pos birth
    cases a; cases b
    simp_all only [Mark.mk.injEq,and_self]

theorem log_inj (pos : 0<k) {xs ys : Log} (eq : log k xs=log k ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => exact ((log_nil pos ys).mp eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (log_nil pos _).mp eq
    | cons y ys =>
      change slab k x ++ log k xs = slab k y ++ log k ys at eq
      obtain ⟨a,b⟩ := List.append_inj eq (by simp)
      rw [slab_inj pos a,ih b]

theorem log_tags (k : Nat) (js : Log) :
    (log k js).map tag=(js.map tag).flatMap (tags k) := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    have first : (slab k a).map tag=tags k (tag a) := by
      rw [slab,List.map_map]
      exact mint_tags _ _ _
    change (slab k a ++ log k js).map tag=_
    rw [List.map_append,first,ih]
    rfl

theorem mint_zero (t s : Nat) (us : List Tag) :
    (Mint t s us).map (fun a => {a with zero:=false})=Mint t s us := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => simp only [Mint,List.map_cons,ih]

theorem mint (k t s : Nat) (us : List Tag) :
    Mint (t*k) (s*k) (us.flatMap (tags k))=log k (Mint t s us) := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons,mint_add,tags_length,← Nat.succ_mul,ih,Mint]
    change _ = slab k ⟨u.1,u.2,t,s,false⟩ ++ _
    simp only [slab,mint_zero,tag]
    rfl

theorem slab_before (pos : 0<k) {a b : Mark} {t : Nat} (mem : b ∈ slab k a) :
    b.tick < t*k ↔ a.tick<t := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,_,low,high⟩ := mint_mem hu
  rw [tags_length,← Nat.succ_mul] at high
  change u.tick<t*k ↔ _
  constructor
  · intro before
    exact (Nat.mul_lt_mul_right pos).mp (Nat.lt_of_le_of_lt low before)
  · intro early
    exact Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right k early)

theorem filter_log (k : Nat) (p r : Mark → Bool)
    (test : ∀ a, ∀ b ∈ slab k a, p b=r a) (js : Log) :
    (log k js).filter p=log k (js.filter r) := by
  induction js with
  | nil => rfl
  | cons x xs ih =>
    change (slab k x ++ log k xs).filter p=_
    rw [List.filter_append,ih,List.filter_cons]
    split
    · rename_i yes
      rw [List.filter_eq_self.mpr (fun b hb => (test x b hb).trans yes)]
      rfl
    · rename_i no
      rw [List.filter_eq_nil_iff.mpr (fun b hb eq => no ((test x b hb).symm.trans eq)),
        List.nil_append]

theorem done_log (pos : 0<k) (t : Nat) (js : Log) :
    done (t*k) (log k js)=log k (done t js) := by
  apply filter_log
  intro a b mem
  simp [expired,slab_before pos mem]

theorem left_log (pos : 0<k) (t : Nat) (js : Log) :
    left (t*k) (log k js)=log k (left t js) := by
  apply filter_log
  intro a b mem
  simp [expired,slab_before pos mem]

theorem issue_log (pos : 0<k) (t s : Nat) (js : Log) :
    issue (t*k) (s*k) (log k js)=log k (issue t s js) := by
  rw [issue,issue,done_log pos,log_tags,mint]

theorem renew_log (pos : 0<k) (t s : Nat) (js : Log) :
    renew (t*k) (s*k) (log k js)=log k (renew t s js) := by
  rw [renew,renew,issue_log pos,left_log pos,log_append]

theorem unit_tags (x t s n : Nat) :
    (unitBlock x t s n).map tag=block x 0 n := by
  induction n <;> simp [unitBlock,tag,block, *]

theorem unit_grow (k x t s n : Nat) :
    (unitBlock x (t*k) (s*k) (n*k)).map tag =
      ((unitBlock x t s n).map tag).flatMap (tags k) := by
  rw [unit_tags,unit_tags]
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.succ_mul,block_add,ih,block,List.flatMap_cons]
    simp only [tags,Nat.zero_add]

theorem fresh (k : Nat) (w : Nat → Nat) (t s : Nat) (xs : IDs) :
    (scheduleMarks (Scale.price k w) (t*k) (s*k) xs).map tag =
      ((scheduleMarks w t s xs).map tag).flatMap (tags k) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [scheduleMarks,Scale.price,List.map_append,List.flatMap_append,
      unit_grow,← Nat.add_mul]
    exact congrArg (List.append _) (ih _)

#print axioms log_inj
#print axioms mint
#print axioms renew_log
#print axioms fresh
end Ticket.Threshold.Dilate
