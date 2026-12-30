import TSCAction

/-! Deciding equality of two block streams by their first common cut.
    This never enumerates the individual units even if the two streams
    were split at different places. -/
namespace Ticket.Threshold.Runs

def front (x : Span) (k : Nat) := {x with low:=x.low+(x.width-k),width:=k}

def drop (x : Span) (k : Nat) (xs : Book) :=
  if x.width=k then xs else {x with clock:=x.clock+k,width:=x.width-k}::xs

def same : Nat → Book → Book → Bool
  | 0,_,_ => true
  | _+1,[],ys => decide (mass ys=0)
  | _+1,x::xs,[] => decide (mass (x::xs)=0)
  | n+1,x::xs,y::ys =>
    let k := min x.width y.width
    (k==0 || front x k==front y k) && same n (drop x k xs) (drop y k ys)

theorem empty_raw (xs : Book) : raw xs=[] ↔ mass xs=0 := by
  rw [← raw_length,List.length_eq_zero_iff]

theorem drop_parts (x : Span) (xs : Book) {k : Nat} (le : k≤x.width) :
    raw (x::xs)=(front x k).raw ++ raw (drop x k xs) := by
  have done : x.completed (x.clock+k)=k := by
    unfold Span.completed
    rw [show x.clock+k-x.clock=k by omega,Nat.min_eq_right le]
  have first : x.before (x.clock+k)=front x k := by simp [Span.before,done,front]
  rw [raw_cons,x.raw_split (x.clock+k),first,List.append_assoc]
  unfold drop
  split
  · rename_i eq
    have all : (x.after (x.clock+k)).raw=[] := by
      apply List.eq_nil_of_length_eq_zero
      rw [span_length,Span.after]
      simp [done,eq]
    rw [all,List.nil_append]
  · rw [raw_cons]
    simp [Span.after,done]

theorem front_unique (x y : Span) (k : Nat) :
    (front x k).raw=(front y k).raw ↔ k=0 ∨ front x k=front y k := by
  constructor
  · intro eq
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      have head := (List.cons.inj eq).1
      have ix := congrArg Mark.x head
      have hx := congrArg Mark.height head
      have ti := congrArg Mark.tick head
      have is := congrArg Mark.issued head
      change x.x=y.x at ix
      change x.low+(x.width-(k+1))+k=y.low+(y.width-(k+1))+k at hx
      change x.issued=y.issued at is
      change x.clock=y.clock at ti
      simp [front,ix,ti,is,Nat.add_right_cancel hx]
  · rintro (rfl|eq)
    · rfl
    · rw [eq]

theorem same_correct {n : Nat} (xs ys : Book) (fuel : xs.length+ys.length≤n) :
    same n xs ys=true ↔ raw xs=raw ys := by
  induction n generalizing xs ys with
  | zero =>
    have a : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    have b : ys=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs; subst ys
    exact iff_of_true rfl rfl
  | succ n ih =>
    cases xs with
    | nil => simp [same,eq_comm (a:=[]),empty_raw]
    | cons x xs =>
      cases ys with
      | nil => simp only [same,decide_eq_true_eq,raw_nil,empty_raw]
      | cons y ys =>
        let k := min x.width y.width
        have bound : (drop x k xs).length+(drop y k ys).length≤n := by
          simp only [List.length_cons] at fuel
          rcases Nat.le_total x.width y.width with le|le
          · rw [show k=x.width from Nat.min_eq_left le]
            simp only [drop,if_true]
            split <;> first | omega | rw [List.length_cons]; omega
          · rw [show k=y.width from Nat.min_eq_right le]
            simp only [drop,if_true]
            split <;> first | omega | rw [List.length_cons]; omega
        rw [same,drop_parts x xs (show k≤x.width from Nat.min_le_left _ _),
          drop_parts y ys (show k≤y.width from Nat.min_le_right _ _)]
        have eq : (front x k).raw.length=(front y k).raw.length := by
          simp [front]
        have cut := ih _ _ bound
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
        rw [← front_unique,cut]
        constructor
        · rintro ⟨a,b⟩
          rw [a,b]
        · exact fun h => List.append_inj h eq

def File.compare (x y : File) : Bool :=
  x.ids==y.ids && x.due==y.due &&
    same (x.jobs.length+y.jobs.length) x.jobs y.jobs

theorem File.compare_true (x y : File) : x.compare y=true ↔ x.unpack=y.unpack := by
  simp only [File.compare,Bool.and_eq_true,beq_iff_eq,same_correct _ _ (Nat.le_refl _),
    File.unpack,Box.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

#print axioms same_correct
#print axioms File.compare_true
end Ticket.Threshold.Runs
