import DescriptorProbe

/-! A finite directory, updated only with newly arriving records. Each
key stores the chosen version ID and its timestamp. The timestamp need
not agree with list order inside a batch. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw

structure Entry where
  version : Nat
  stamp : Nat
deriving Repr, DecidableEq

abbrev Directory := Std.HashMap Nat Entry

def put (k : Schema) (m : Directory) (x : Nat) : Directory :=
  let a := k.key x
  let t := k.stamp x
  let r := m.insert a ⟨x,t⟩
  match m[a]? with
  | none => r
  | some y => if y.stamp ≤ t then r else m

def update (k : Schema) (m : Directory) (fresh : IDs) : Directory :=
  fresh.foldl (put k) m

def ids (m : Directory) : IDs := m.toList.map (fun p => p.2.version)

structure Valid (k : Schema) (u : IDs) (m : Directory) : Prop where
  entry : ∀ a r, m[a]? = some r →
    r.version ∈ u ∧ k.key r.version = a ∧ k.stamp r.version = r.stamp
  max : ∀ x ∈ u, ∃ r, m[k.key x]? = some r ∧ k.stamp x ≤ r.stamp

theorem empty (k : Schema) : Valid k [] ∅ := by
  constructor <;> simp

theorem Valid.put {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m) (x : Nat) :
    Valid k (u ++ [x]) (put k m x) := by
  by_cases overwrite : ∃ r, m[k.key x]? = some r ∧ k.stamp x < r.stamp
  · obtain ⟨r,hit,big⟩ := overwrite
    have same : Current.put k m x = m := by simp only [Current.put,hit,if_neg (Nat.not_le_of_gt big)]
    rw [same]
    constructor
    · intro a t mt
      obtain ⟨member,key,time⟩ := ok.entry _ _ mt
      exact ⟨List.mem_append_left _ member,key,time⟩
    · intro y hy
      rcases List.mem_append.mp hy with prev|now
      · exact ok.max _ prev
      · obtain rfl := List.mem_singleton.mp now
        exact ⟨r,hit,Nat.le_of_lt big⟩
  · have upper : ∀ r, m[k.key x]? = some r → r.stamp ≤ k.stamp x :=
      fun r hit => Nat.le_of_not_gt (fun h => overwrite ⟨r,hit,h⟩)
    have same : Current.put k m x = m.insert (k.key x) ⟨x,k.stamp x⟩ := by
      rw [Current.put]
      cases hit : m[k.key x]? with
      | none => rfl
      | some r => simp only [if_pos (upper r hit)]
    rw [same]
    constructor
    · intro a t mt
      rw [Std.HashMap.getElem?_insert] at mt
      split at mt
      · rename_i eq
        obtain rfl := Option.some.inj mt
        exact ⟨List.mem_append_right _ List.mem_cons_self,eq_of_beq eq,rfl⟩
      · obtain ⟨member,key,time⟩ := ok.entry _ _ mt
        exact ⟨List.mem_append_left _ member,key,time⟩
    · intro y hy
      rw [Std.HashMap.getElem?_insert]
      rcases List.mem_append.mp hy with prev|now
      · obtain ⟨r,hit,le⟩ := ok.max _ prev
        split
        · rename_i eq
          rw [← eq_of_beq eq] at hit
          exact ⟨_,rfl,Nat.le_trans le (upper r hit)⟩
        · exact ⟨r,hit,le⟩
      · obtain rfl := List.mem_singleton.mp now
        simp

theorem Valid.update {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m) (fresh : IDs) :
    Valid k (u ++ fresh) (update k m fresh) := by
  induction fresh generalizing u m with
  | nil => simpa only [List.append_nil] using ok
  | cons x xs ih =>
    have step := ih (ok.put x)
    rw [List.append_assoc,List.singleton_append] at step
    exact step

theorem mem_ids {x : Nat} {m : Directory} :
    x ∈ ids m ↔ ∃ (a : Nat) (r : Entry), m[a]? = some r ∧ r.version = x := by
  constructor
  · intro hx
    obtain ⟨⟨a,r⟩,mem,eq⟩ := List.mem_map.mp hx
    exact ⟨a,r,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,eq⟩
  · rintro ⟨a,r,hit,rfl⟩
    exact List.mem_map.mpr ⟨(a,r),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩

theorem Valid.keys {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m) :
    (ids m).map k.key = m.keys := by
  rw [ids,List.map_map,← Std.HashMap.map_fst_toList_eq_keys]
  apply List.map_congr_left
  rintro ⟨a,r⟩ mem
  exact (ok.entry _ _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem)).2.1

theorem Valid.nodup {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m) :
    (ids m).Nodup := by
  have nd : List.Pairwise (fun a b => (a == b) = false) m.keys := Std.HashMap.distinct_keys
  rw [← ok.keys,List.pairwise_map] at nd
  apply nd.imp
  intro x y diff eq
  subst y
  simp at diff

theorem ids_size (m : Directory) : (ids m).length = m.size := by
  rw [ids,List.length_map,Std.HashMap.length_toList]

theorem Valid.selected {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m)
    {x : Nat} (hx : x ∈ ids m) : x ∈ u ∧ Fresh k u x := by
  obtain ⟨a,r,hit,rfl⟩ := mem_ids.mp hx
  obtain ⟨here,key,time⟩ := ok.entry _ _ hit
  refine ⟨here,?_⟩
  intro y hy eq
  obtain ⟨t,mt,le⟩ := ok.max _ hy
  rw [eq,key,hit] at mt
  obtain rfl := Option.some.inj mt
  rw [time]; exact le

theorem Valid.live {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m)
    {xs : List IDs} (ord : Ordered k xs) (sub : u ⊆ xs.flatten) (x : Nat) :
    x ∈ ids m ↔ x ∈ u ∧ Fresh k u x := by
  refine ⟨ok.selected,?_⟩
  rintro ⟨here,live⟩
  obtain ⟨r,hit,ge⟩ := ok.max _ here
  obtain ⟨hy,key,time⟩ := ok.entry _ _ hit
  have eq := ord.unique r.version (sub hy) x (sub here) key
    (Nat.le_antisymm (live _ hy key) (time.symm ▸ ge))
  exact mem_ids.mpr ⟨_,_,hit,eq⟩

theorem Valid.same {k : Schema} {u : IDs} {m : Directory} (ok : Valid k u m)
    (x : Nat) : Fresh k (ids m) x ↔ Fresh k u x := by
  constructor
  · intro live y hy eq
    obtain ⟨r,hit,le⟩ := ok.max _ hy
    obtain ⟨_,key,time⟩ := ok.entry _ _ hit
    exact Nat.le_trans (time.symm ▸ le) (live _ (mem_ids.mpr ⟨_,_,hit,rfl⟩) (key.trans eq))
  · exact fun live => earlier (fun _ h => (ok.selected h).1) live

#print axioms Valid.update
#print axioms Valid.nodup
#print axioms Valid.keys
#print axioms Valid.live
#print axioms Valid.same
end Ticket.LSM.Current
