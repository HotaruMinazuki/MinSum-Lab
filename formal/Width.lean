import Latest
import WholeSurface

/-! Number of physical files after retirement, even if prices are zero.
A retained file has a current head. Heads chosen in two different files
have distinct keys. Any finite list of keys covering the universe suffices. -/
namespace Ticket.LSM.Discard
open Machine Machine.Raw Surface

def current (k : Schema) (u : IDs) (x : Nat) := decide (x ∈ u ∧ Fresh k u x)

theorem count_by_heads {k : Schema} {u : IDs} {c : Path.Frame}
    (sub : ∀ f ∈ c, f ⊆ u) :
    (prune k u c).length ≤ ((c.flatMap (payload k)).filter (current k u)).length := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons f c ih =>
    have now := sub f List.mem_cons_self
    have past := ih (fun g hg => sub g (List.mem_cons_of_mem _ hg))
    simp only [List.flatMap_cons,List.filter_append,List.length_append]
    rw [prune,List.filter_cons]
    split
    · rename_i paid
      obtain ⟨x,hx,xf,live⟩ := of_decide_eq_true paid
      have credit : x ∈ (payload k f).filter (current k u) :=
        List.mem_filter.mpr ⟨mem_payload.mpr ⟨xf,earlier now live⟩,decide_eq_true ⟨hx,live⟩⟩
      have p := List.length_pos_of_mem credit
      change (prune k u c).length+1 ≤ _
      omega
    · exact Nat.le_trans past (Nat.le_add_left _ _)

theorem ones (xs : IDs) : total (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons,List.length_cons,ih,Nat.add_comm]

theorem count_by_keys {k : Schema} {xs : List IDs} {i : Nat} {ns keys : IDs}
    (ord : Ordered k xs) (nd : ns.Nodup)
    (covers : ∀ x ∈ arrived xs i, k.key x ∈ keys) :
    (ns.filter (current k (arrived xs i))).length ≤ keys.length := by
  let hs := ns.filter (current k (arrived xs i))
  have hit (x : Nat) (h : x ∈ hs) : x ∈ arrived xs i ∧ Fresh k (arrived xs i) x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have distinct : (hs.map k.key).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ nd)
    intro a b ha hb diff eq
    obtain ⟨au,f⟩ := hit a ha
    obtain ⟨bu,g⟩ := hit b hb
    exact diff (ord.unique a (arrived_sub xs i au) b (arrived_sub xs i bu) eq
      (Nat.le_antisymm (g a au eq) (f b bu eq.symm)))
  have comp : total (fun _ => 1) (hs.map k.key) ≤ total (fun _ => 1) keys := by
    apply support distinct
    intro key h _
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨covers x (hit x hx).1,Nat.le_refl _⟩
  simpa only [ones,List.length_map] using comp

theorem view_scan (k : Schema) (xs : List IDs) (cs : List Path.Frame) (i j : Nat) :
    Path.view (scan k xs i cs) j =
      prune k (arrived xs (i+j)) (Path.view cs j) := by
  induction cs generalizing i j with
  | nil => simp [Path.view,scan,prune]
  | cons c cs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have h := ih (i+1) j
      rw [show i+1+j = i+(j+1) by omega] at h
      exact h

theorem view_sub {xs : List IDs} {fs : List Path.Frame} {i : Nat}
    (good : Raw.Covers xs fs) (hi : i < xs.length) :
    ∀ f ∈ Path.view fs i, f ⊆ arrived xs i := by
  have len : i < fs.length := by rw [← good.1]; exact hi
  rw [Path.view,List.getElem?_eq_getElem len]
  intro f hf x hx
  exact ((good.2 i len).2.2 x).mpr ⟨f,hf,hx⟩

theorem width {k : Schema} {xs : List IDs} {vs : List Path.Frame} {i : Nat} {keys : IDs}
    (ord : Ordered k xs) (u : valid xs) (cert : Whole.Certified xs vs)
    (hi : i < xs.length) (covers : ∀ x ∈ arrived xs i, k.key x ∈ keys) :
    (Path.view (collect k xs (project k xs vs)) i).length ≤ keys.length := by
  rw [collect,view_scan,Nat.zero_add]
  have legal := (projection ord u (p:=fun _ _ => 0)
    (by intro x i j hx ij hi; exact Nat.le_refl _) cert.legal).1
  exact Nat.le_trans (count_by_heads (view_sub legal hi))
    (count_by_keys ord (payload_nodup ord u cert hi) covers)

#print axioms width
end Ticket.LSM.Discard

namespace Ticket.Dyadic.Latest
open Machine Machine.Raw

theorem width {k : LSM.Schema} {xs : List IDs} {i : Nat} {keys : IDs}
    (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers) (hi : i < xs.length)
    (covers : ∀ x ∈ arrived xs i, k.key x ∈ keys) :
    (Path.view (output k xs obs) i).length ≤ keys.length := by
  obtain ⟨fs,cert,eq⟩ := Whole.quick_lsm u k obs
  rw [output,eq]
  exact LSM.Discard.width ord u cert hi covers

#print axioms Ticket.Dyadic.Latest.width
end Ticket.Dyadic.Latest
