module

public import SphereContributions.Defs

/-! The cut definition of a star agrees with vertex deletion. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m : ℕ} {H : Graph n} {S T : Finset (Vertex n)}

private theorem trapped (h : Disjoint (crossing S T) H) {x y : ↥(S ∪ T)}
    (hr : (survivors H (S ∪ T)).Reachable x y) (hx : x.val ∈ S) : y.val ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | @tail v w _ he ih =>
    rcases mem_union.mp w.property with hw | hw
    · exact hw
    exfalso
    rcases he with ⟨hlt, he⟩ | ⟨hlt, he⟩
    · exact disjoint_left.mp h (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩, Or.inl ⟨ih, hw⟩⟩) he
    · exact disjoint_left.mp h (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩, Or.inr ⟨ih, hw⟩⟩) he

private theorem cut_necessary (hs : survives H) : hits (cuts n) H := by
  intro C hC h
  obtain ⟨S, T, ⟨i, hi⟩, ⟨j, hj⟩, hd, hN, rfl⟩ := (mem_filter.mp hC).2
  let x : ↥(S ∪ T) := ⟨i, mem_union_left _ hi⟩
  let y : ↥(S ∪ T) := ⟨j, mem_union_right _ hj⟩
  exact disjoint_left.mp hd (trapped h ((hs _ hN).preconnected x y) hi) hj

private theorem cut_sufficient (hn : 2 ≤ n) (h : hits (cuts n) H) : survives H := by
  intro W hw
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, nonempty_coe_sort.mpr (card_pos.mp (by omega))⟩
  intro x y
  by_contra hy
  let P (i : Vertex n) := ∃ hi : i ∈ W, (survivors H W).Reachable x ⟨i, hi⟩
  let S := W.filter P
  let T := W.filter (fun i => ¬P i)
  have hx : x.val ∈ S :=
    mem_filter.mpr ⟨x.property, x.property, SimpleGraph.Reachable.refl x⟩
  have hy' : y.val ∈ T := mem_filter.mpr ⟨y.property, fun ⟨_, p⟩ => hy p⟩
  have hd : Disjoint S T :=
    disjoint_left.mpr fun _ hs ht => (mem_filter.mp ht).2 (mem_filter.mp hs).2
  have he : S ∪ T = W := by
    ext i
    simp only [S, T, mem_union, mem_filter]
    tauto
  obtain ⟨⟨i,j⟩, hc, hij⟩ := not_disjoint_iff.mp (h (crossing S T)
    (mem_filter.mpr ⟨mem_univ _, S, T, ⟨_, hx⟩, ⟨_, hy'⟩, hd, he ▸ hw, rfl⟩))
  obtain ⟨hij', hst⟩ := mem_filter.mp hc
  have hlt := (mem_filter.mp hij').2
  rcases hst with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · obtain ⟨a, p⟩ := (mem_filter.mp hi).2
    obtain ⟨b, hn⟩ := mem_filter.mp hj
    have adj : (survivors H W).Adj ⟨i,a⟩ ⟨j,b⟩ := Or.inl ⟨hlt, hij⟩
    exact hn ⟨b, p.trans adj.reachable⟩
  · obtain ⟨a, p⟩ := (mem_filter.mp hj).2
    obtain ⟨b, hn⟩ := mem_filter.mp hi
    have adj : (survivors H W).Adj ⟨j,a⟩ ⟨i,b⟩ := Or.inr ⟨hlt, hij⟩
    exact hn ⟨b, p.trans adj.reachable⟩

/-- At order at least three the star family consists of the labelled graphs
of the given size that stay connected upon deletion of a vertex. -/
theorem stars_eq (hn : 2 ≤ n) (m : ℕ) :
    stars n m = ((bonds n).powersetCard m).filter survives := by
  exact filter_congr fun _ _ => ⟨cut_sufficient hn, cut_necessary⟩

end

end SphereContributions
