module

public import Arms.Dense

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [TopologicalSpace X] {p : X} {o : Prop}
  {n : ℕ} {O U : Set X}

theorem minimum (lo : Floor o p n O) (h : allowed o p U) (s : U ⊆ O)
    {ι : Type} [Fintype ι] (F : ι → Set X) (c : ∀ i, IsPreconnected (F i))
    (sub : ∀ i, F i ⊆ frontier U) (cov : ∀ x ∈ frontier U, ∃ i, x ∈ F i) :
    n ≤ Fintype.card ι := by
  let e := Fintype.equivFin ι
  refine lo U h s _ ⟨fun i => F (e.symm i), fun _ => c _, Subset.antisymm ?_
    (iUnion_subset fun _ => sub _)⟩
  intro x hx
  obtain ⟨i, m⟩ := cov x hx
  exact mem_iUnion.mpr ⟨e i, by simpa using m⟩

theorem private_point (lo : Floor o p n O) (h : allowed o p U) (s : U ⊆ O)
    {F : Fin n → Set X} (c : ∀ i, IsPreconnected (F i)) (e : frontier U = ⋃ i, F i)
    (i : Fin n) : (F i).Nonempty := by
  by_contra miss
  have lt : Fintype.card {j : Fin n // j ≠ i} < n := by
    simpa using Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (not_not.mpr rfl)
  refine lt.not_ge (minimum lo h s (fun j : {j : Fin n // j ≠ i} => F j)
    (fun _ => c _) (fun j => by rw [e]; exact subset_iUnion F j) ?_)
  intro x hx
  rw [e, mem_iUnion] at hx
  obtain ⟨j, m⟩ := hx
  exact ⟨⟨j, fun eq => miss ⟨x, eq ▸ m⟩⟩, m⟩

theorem collapse (lo : Floor o p n O) {V : Set X}
    (h : allowed o p V) (s : V ⊆ O)
    {F : Fin n → Set X} (c : ∀ i, IsPreconnected (F i)) (e : frontier U = ⋃ i, F i)
    {K : Set X} (con : IsPreconnected K) (v : frontier V = frontier U ∪ K)
    {i j : Fin n} (ne : i ≠ j) (a : (K ∩ F i).Nonempty) (b : (K ∩ F j).Nonempty) :
    False := by
  let G (l : {l : Fin n // l ≠ j}) := if l.val = i then K ∪ F i ∪ F j else F l
  let i' : {l : Fin n // l ≠ j} := ⟨i, ne⟩
  have gi : G i' = K ∪ F i ∪ F j := ite_eq_left rfl
  have lt : Fintype.card {l : Fin n // l ≠ j} < n := by
    simpa using Fintype.card_subtype_lt (p := fun l => l ≠ j) (x := j) (not_not.mpr rfl)
  have t : ∀ l, F l ⊆ frontier U := fun l => by rw [e]; exact subset_iUnion F l
  refine lt.not_ge (minimum lo h s G ?_ ?_ ?_)
  · intro l
    dsimp [G]
    split
    · exact (con.union' a (c i)).union' (b.mono (inter_subset_inter_left _ subset_union_left)) (c j)
    · exact c _
  · intro l
    rw [v]
    dsimp [G]
    split
    · exact union_subset (union_subset subset_union_right ((t i).trans subset_union_left))
        ((t j).trans subset_union_left)
    · exact (t _).trans subset_union_left
  · intro x hx
    rw [v, e, mem_union, mem_iUnion] at hx
    rcases hx with ⟨l, m⟩ | m
    · by_cases li : l = i
      · exact ⟨i', gi.symm ▸ Or.inl (Or.inr (li ▸ m))⟩
      by_cases lj : l = j
      · exact ⟨i', gi.symm ▸ Or.inr (lj ▸ m)⟩
      · exact ⟨⟨l, lj⟩, by simpa [G, li] using m⟩
    · exact ⟨i', gi.symm ▸ Or.inl (Or.inl m)⟩

end Arms
