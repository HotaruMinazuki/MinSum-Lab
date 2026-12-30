import CurrentHeadMap

/-! Query and cache only current versions. A version ceasing to be
current is permanently absent from later quotation tables. The width
still uses the total version count, as in the certified controller. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Dyadic Surface

def refresh (m : Directory) (old : Cached.Cache) (i : Nat) (u : IDs)
    (row : Nat → Nat) : Cached.Cache :=
  let d := Cached.request i u
  ⟨d,Cached.request_pos i u,Cached.fill (ids m) (Cached.restrict old d row) ∅⟩

structure Compact (k : Schema) (u : IDs) (small full : Cached.Cache) : Prop where
  width : small.width = full.width
  exact : ∀ x, small.prices[x]? = if Fresh k u x then full.prices[x]? else none

theorem initial (k : Schema) : Compact k [] Cached.initial Cached.initial := by
  refine ⟨rfl,?_⟩
  intro x
  simp [Cached.initial]

theorem Valid.perm {k : Schema} {m : Directory} {u : IDs}
    (ok : Valid k u m) {xs : List IDs} (ord : Ordered k xs) (sub : u ⊆ xs.flatten)
    (nd : u.Nodup) : (ids m).Perm (payload k u) := by
  apply Descriptor.perm_of_same ok.nodup (List.Pairwise.filter _ nd)
  exact ⟨fun x h => mem_payload.mpr (ok.selected h),
    fun x h => (ok.live ord sub x).mpr (mem_payload.mp h)⟩

theorem refresh_get (m : Directory) (old : Cached.Cache) (i : Nat) (u : IDs)
    (row : Nat → Nat) (x : Nat) :
    (refresh m old i u row).prices[x]? =
      if x ∈ ids m then some (Cached.restrict old (Cached.request i u) row x) else none := by
  simp [refresh,Cached.get_fill]

theorem contains (m : Directory) (old : Cached.Cache) (i : Nat) (u : IDs)
    (row : Nat → Nat) (x : Nat) :
    (refresh m old i u row).prices.contains x = true ↔ x ∈ ids m := by
  rw [Std.HashMap.contains_eq_isSome_getElem?,refresh_get]
  by_cases hx : x ∈ ids m <;> simp [hx]

theorem refresh_iff {k : Schema} {m : Directory} {u : IDs}
    (ok : Valid k u m) {xs : List IDs} (ord : Ordered k xs) (sub : u ⊆ xs.flatten)
    (old : Cached.Cache) (i : Nat) (row : Nat → Nat) (x : Nat) :
    (refresh m old i u row).prices.contains x = true ↔ x ∈ u ∧ Fresh k u x :=
  (contains _ _ _ _ _ _).trans (ok.live ord sub x)

theorem keys_nodup (m : Cached.Table) : m.keys.Nodup := by
  have pairwise : List.Pairwise (fun a b => (a == b) = false) m.keys := Std.HashMap.distinct_keys
  apply pairwise.imp
  intro x y diff eq
  subst y
  simp at diff

theorem refresh_size {k : Schema} {m : Directory} {u : IDs} (ok : Valid k u m)
    (old : Cached.Cache) (i : Nat) (row : Nat → Nat) :
    (refresh m old i u row).prices.size = m.size := by
  let new := refresh m old i u row
  have same : Path.Same new.prices.keys (ids m) := by
    have ext : ∀ x, x ∈ new.prices.keys ↔ x ∈ ids m := fun x =>
      Std.HashMap.mem_keys.trans (Std.HashMap.mem_iff_contains.trans (contains _ _ _ _ _ _))
    exact ⟨fun x => (ext x).mp,fun x => (ext x).mpr⟩
  have len := (Descriptor.perm_of_same (keys_nodup _) ok.nodup same).length_eq
  rw [Std.HashMap.length_keys,ids_size] at len
  exact len

theorem Compact.next {k : Schema} {u fresh : IDs} {small full : Cached.Cache}
    (old : Compact k u small full) {m : Directory} (ok : Valid k (u ++ fresh) m)
    {xs : List IDs} (ord : Ordered k xs) (sub : u ++ fresh ⊆ xs.flatten)
    (i : Nat) (row : Nat → Nat) :
    Compact k (u ++ fresh) (refresh m small i (u ++ fresh) row)
      (Cached.refresh full i (u ++ fresh) row) := by
  refine ⟨rfl,?_⟩
  intro x
  rw [refresh_get,Cached.refresh_get]
  by_cases live : Fresh k (u ++ fresh) x
  · have thenLive := earlier (a:=u) (fun _ h => List.mem_append_left _ h) live
    simp only [ok.live ord sub x,live,and_true,if_true,Cached.restrict,old.width,
      old.exact x,if_pos thenLive]
  · simp only [ok.live ord sub x,live,and_false,if_false]

theorem Compact.lookup {k : Schema} {u : IDs} {small full : Cached.Cache}
    (ok : Compact k u small full) :
    Cached.lookup small = Cached.adjusted (some k) u (Cached.lookup full) := by
  funext x
  by_cases live : Fresh k u x <;>
    simp only [Cached.adjusted,Cached.lookup,ok.exact x,live,if_true,if_false,
      Option.getD_none,ok.width]

theorem refresh_local {m : Directory} {f g : Nat → Nat}
    (eq : ∀ x ∈ ids m, f x = g x) (c : Cached.Cache) (u : IDs) (i : Nat) :
    refresh m c i u f = refresh m c i u g := by
  have same : ∀ x ∈ ids m, Cached.restrict c (Cached.request i u) f x =
      Cached.restrict c (Cached.request i u) g x := by
    intro x hx
    simp only [Cached.restrict,eq x hx]
  simp only [refresh,Quick.fill_eq same]

#print axioms Valid.perm
#print axioms refresh_iff
#print axioms refresh_size
#print axioms Compact.next
#print axioms Compact.lookup
#print axioms refresh_local
end Ticket.LSM.Current
