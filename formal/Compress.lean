import Fuse

namespace Ticket.Fuse
open Machine Machine.Raw

def compress (xs : List IDs) (q i : Nat) (prev : Path.Frame) :
    List Path.Frame → List Column
  | [] => []
  | c::cs => bundle (arrived xs i) (i*q) ((Path.New prev c).map (Path.launch q i cs)) ++
      compress xs q (i+1) c cs

def debit (xs : List IDs) (err : Nat → Nat) (i n : Nat) :=
  total (fun t => (arrived xs t).length * err t) (List.range' i n)

def Deficit (xs : List IDs) (p r : Path.Input) (err : Nat → Nat) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i, p.price i x ≤ r.price i x + err i

theorem chain {a b c d : List Column} (ac : Refines a c) (bd : Refines b d) :
    Refines (a++b) (c++d) := by
  intro f hf x t h
  rcases List.mem_append.mp hf with left|right
  · obtain ⟨g,hg,cov⟩ := ac f left x t h
    exact ⟨g,List.mem_append_left _ hg,cov⟩
  · obtain ⟨g,hg,cov⟩ := bd f right x t h
    exact ⟨g,List.mem_append_right _ hg,cov⟩

theorem cost_join (m : Model) (cs ds : List Column) :
    cost m (cs++ds) = cost m cs + cost m ds := total_join _ _ _

theorem debit_succ (xs : List IDs) (err : Nat → Nat) (i n : Nat) :
    debit xs err i (n+1) = (arrived xs i).length * err i + debit xs err (i+1) n := by
  rw [debit,List.range'_succ]
  rfl

theorem combine {p r : Path.Input} {q : Nat} {xs : List IDs} {err : Nat → Nat}
    (pos : 0 < q) (unique : valid xs) (born : p.born = birth xs) (gap : Deficit xs p r err)
    {i : Nat} {prev : Path.Frame} {cs : List Path.Frame} (stop : i+cs.length ≤ xs.length)
    (ok : ∀ c ∈ Path.emit q i prev cs, Available (p.grid q pos) c) :
    let new := compress xs q i prev cs
    (∀ d ∈ new, Available (p.grid q pos) d) ∧ Refines (Path.emit q i prev cs) new ∧
    cost (p.grid q pos) new ≤ cost (r.grid q pos) (Path.emit q i prev cs) + debit xs err i cs.length := by
  induction cs generalizing i prev with
  | nil => exact ⟨fun _ h => by contradiction,fun _ h => by contradiction,Nat.le_refl _⟩
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    rw [Path.emit,List.forall_mem_append] at ok
    obtain ⟨endOK,fine,paid⟩ := ih (by omega) ok.2
    have here : ∀ x, x ∈ arrived xs i ↔ (p.grid q pos).born x ≤ i*q := by
      intro x
      rw [in_universe inside,← born]
      exact (Nat.mul_le_mul_right_iff pos).symm
    have step : ∀ x ∈ arrived xs i,
        (p.grid q pos).price (i*q) x ≤ (r.grid q pos).price (i*q) x + err i := by
      simpa only [Path.Input.grid,Nat.mul_div_cancel _ pos] using gap i inside
    have same : ∀ f ∈ (Path.New prev c).map (Path.launch q i cs), f.lo = i*q := by
      intro f hf
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      rfl
    obtain ⟨nowOK,sub,current⟩ :=
      coalesce (LSM.arrived_nd unique i) here same ok.1 step
    simp only [compress,Path.emit,List.length_cons,debit_succ,cost_join,List.forall_mem_append]
    exact ⟨⟨nowOK,endOK⟩,chain sub fine,by omega⟩

theorem compressed {p r : Path.Input} {q : Nat} {xs : List IDs} {err : Nat → Nat}
    (pos : 0 < q) (unique : valid xs) (born : p.born = birth xs) (gap : Deficit xs p r err)
    {cs : List Path.Frame} (ok : Path.Original p cs) (other : Path.Original r cs)
    (len : p.steps = xs.length) :
    ∃ new, Cover (p.grid q pos) new ∧ cost (p.grid q pos) new ≤
      Path.build r cs + Path.reads cs*q + debit xs err 0 xs.length := by
  obtain ⟨legal,_⟩ := Path.grid_bridge pos ok
  have size := ok.1.symm.trans len
  obtain ⟨ok',kept,lower⟩ := combine pos unique born gap (i:=0) (prev:=[]) (cs:=cs)
    (by omega) legal.1
  refine ⟨_,⟨ok',?_⟩,?_⟩
  · intro x t release stop
    obtain ⟨c,hc,m⟩ := legal.2 x t release stop
    exact kept c hc x t m
  · have eq := (Path.grid_bridge pos other).2
    rw [← eq,← size]
    exact lower

end Ticket.Fuse
