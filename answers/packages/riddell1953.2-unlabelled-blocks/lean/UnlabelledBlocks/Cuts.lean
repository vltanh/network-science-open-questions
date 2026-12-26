module

public import UnlabelledBlocks.Sieve

/-! The cut family detects connectivity of every induced graph after small vertex deletions. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n r m : ℕ}

variable {U V : Finset (Fin n)} {X : Graph n}

theorem hit_cut : ¬Disjoint (crossEdges U V) X ↔
    ∃ i ∈ U, ∃ j ∈ V, ({i, j} : Finset (Fin n)) ∈ X := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp he
    exact ⟨i, (mem_product.mp hij).1, j, (mem_product.mp hij).2, hx⟩
  · rintro ⟨i, hi, j, hj, hx⟩
    exact ⟨_, mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩, hx⟩

theorem hits_iff : Hits (cuts n r) X ↔
    ∀ U V : Finset (Fin n), U.Nonempty → V.Nonempty → Disjoint U V →
      n < #U + #V + r → ∃ i ∈ U, ∃ j ∈ V, ({i, j} : Finset (Fin n)) ∈ X := by
  constructor
  · intro h U V hU hV hd hs
    exact hit_cut.mp (h _ (mem_filter.mpr ⟨mem_univ _, U, V, hU, hV, hd, hs, rfl⟩))
  · intro h D hD
    obtain ⟨U, V, hU, hV, hd, hs, rfl⟩ := (mem_filter.mp hD).2
    exact hit_cut.mpr (h U V hU hV hd hs)

private theorem cannot_cross (h : Disjoint (crossEdges U V) X)
    {x y : ↥(U ∪ V)} (hr : (onVertices X (U ∪ V)).Reachable x y)
    (hx : x.val ∈ U) : y.val ∈ U := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | @tail v w _ hvw ih =>
    rcases mem_union.mp w.property with hw | hw
    · exact hw
    · exact False.elim (hit_cut.mpr ⟨_, ih, _, hw, hvw.2⟩ h)

private theorem survives_hits (h : Survives X r) : Hits (cuts n r) X := by
  refine hits_iff.mpr ?_
  intro U V hU hV hd hs
  apply hit_cut.mp
  intro hmiss
  rw [← card_union_of_disjoint hd] at hs
  obtain ⟨i, hi⟩ := hU
  obtain ⟨j, hj⟩ := hV
  let a : ↥(U ∪ V) := ⟨i, mem_union_left _ hi⟩
  let b : ↥(U ∪ V) := ⟨j, mem_union_right _ hj⟩
  exact disjoint_left.mp hd (cannot_cross hmiss ((h _ hs).preconnected a b) hi) hj

private theorem hits_survives (hr : r < n) (h : Hits (cuts n r) X) : Survives X r := by
  intro W hw
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, nonempty_coe_sort.mpr (card_pos.mp (by omega))⟩
  intro x y
  by_contra hy
  let P (i : Fin n) := ∃ hi : i ∈ W, (onVertices X W).Reachable x ⟨i, hi⟩
  let U := W.filter P
  let V := W.filter (fun i => ¬P i)
  have hx : x.val ∈ U :=
    mem_filter.mpr ⟨x.property, x.property, SimpleGraph.Reachable.refl x⟩
  have hy' : y.val ∈ V :=
    mem_filter.mpr ⟨y.property, fun ⟨_, h⟩ => hy h⟩
  have hd : Disjoint U V :=
    disjoint_left.mpr fun _ hu hv => (mem_filter.mp hv).2 (mem_filter.mp hu).2
  have hu : U ∪ V = W := by
    ext i
    simp only [U, V, mem_union, mem_filter]
    tauto
  rw [← hu, card_union_of_disjoint hd] at hw
  obtain ⟨i, hi, j, hj, he⟩ :=
    hits_iff.mp h U V ⟨_, hx⟩ ⟨_, hy'⟩ hd hw
  obtain ⟨hiW, hri⟩ := (mem_filter.mp hi).2
  obtain ⟨hjW, hnj⟩ := mem_filter.mp hj
  have adj : (onVertices X W).Adj ⟨i, hiW⟩ ⟨j, hjW⟩ :=
    ⟨fun eq => disjoint_iff_ne.mp hd i hi j hj (congrArg Subtype.val eq), he⟩
  exact hnj ⟨hjW, hri.trans adj.reachable⟩

/-- Deleting fewer than r vertices preserves connectivity exactly when
every cut of sufficiently large support contains an edge. -/
theorem survives_iff (hr : r < n) (X : Graph n) :
    Survives X r ↔ Hits (cuts n r) X :=
  ⟨survives_hits, hits_survives hr⟩

end

end UnlabelledBlocks
