module

public import MayerRatios.BfsPartition
public import MayerRatios.BfsProducts

@[expose] public section

namespace MayerRatios

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}

namespace Tree

variable [Fintype ι] {t : Tree ι} {p : ι → ℝ}
  {G : SimpleGraph (Option ι)} {s : Finset (Sym2 (Option ι))}

private def augment (t : Tree ι) (s : Finset (Sym2 (Option ι))) :
    SimpleGraph (Option ι) := fromEdgeSet ↑(t.mandatory ∪ s)

private lemma augment_edges (h : s ⊆ t.optional p) :
    (augment t s).edgeFinset = t.mandatory ∪ s := by
  ext e
  rw [mem_edgeFinset,augment,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet,mem_coe]
  exact ⟨And.left,fun he =>
    ⟨he,admissible_nondiagonal (union_subset_union (Subset.refl _) h he)⟩⟩

private lemma mem_filtered :
    G ∈ (connectedGraphs ι).filter (t.inInterval p) ↔ t.inInterval p G := by
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨mem_filter.mpr ⟨mem_univ _,h.connected⟩,h⟩⟩

/-- Expanding the optional edge factors indexes the graphs in a fixed interval. -/
lemma interval_expansion (t : Tree ι) (p : ι → ℝ) (w : Sym2 (Option ι) → ℝ) :
    (∑ G ∈ (connectedGraphs ι).filter (t.inInterval p), ∏ e ∈ G.edgeFinset, w e) =
      (∏ e ∈ t.mandatory, w e) * ∏ e ∈ t.optional p, (1 + w e) := by
  rw [prod_one_add,mul_sum]
  refine sum_bij' (fun G _ => G.edgeFinset \ t.mandatory) (fun s _ => augment t s)
    ?_ ?_ ?_ ?_ ?_
  · intro G hG
    apply mem_powerset.mpr
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    exact (mem_union.mp ((mem_filtered.mp hG).2 he)).resolve_left hn
  · intro s hs
    rw [mem_filtered,inInterval,augment_edges (mem_powerset.mp hs)]
    exact ⟨subset_union_left,union_subset_union (Subset.refl _) (mem_powerset.mp hs)⟩
  · intro G hG
    rw [augment,union_sdiff_of_subset (mem_filtered.mp hG).1,coe_edgeFinset,
      fromEdgeSet_edgeSet]
  · intro s hs
    have ho := mem_powerset.mp hs
    rw [augment_edges ho,union_sdiff_cancel_left
      (disjoint_of_subset_right ho (t.mandatory_disjoint_optional p))]
  · intro G hG
    rw [mul_comm,prod_sdiff (mem_filtered.mp hG).1]

end Tree

/-- Summing signed graph weights inside a fixed interval. -/
theorem penroseInterval [Fintype ι] {f : Space d → ℝ} (he : ∀ y, f (-y) = f y)
    {p : ι → ℝ} (hp : Function.Injective p) (x : ι → Space d) (t : Tree ι) :
    (∑ G ∈ (connectedGraphs ι).filter (t.inInterval p), graphKernel f G x) =
      (-1 : ℝ) ^ Fintype.card ι * t.positioned f (x,p) := by
  unfold graphKernel
  rw [t.interval_expansion p (bondFactor f x),t.mandatory_product he,t.optional_product he hp,
    mul_assoc]
  rfl

/-- The fixed-position connected sum for any strict priority order. -/
theorem penroseIdentity [Fintype ι] {f : Space d → ℝ} (he : ∀ y, f (-y) = f y)
    {p : ι → ℝ} (hp : Function.Injective p) (x : ι → Space d) :
    connectedKernel ι f x =
      (-1 : ℝ) ^ Fintype.card ι * ∑' t : Tree ι, t.positioned f (x,p) := by
  rw [tsum_fintype,mul_sum]
  simp_rw [← penroseInterval he hp x,sum_filter]
  rw [sum_comm,connectedKernel]
  refine sum_congr rfl fun G hG => ?_
  obtain ⟨t,ht,hu⟩ := (penrosePartition hp G).1.mp (mem_filter.mp hG).2
  rw [sum_eq_single_of_mem t (mem_univ _),ite_eq_left ht]
  intro s _ hn
  exact ite_eq_right (fun hs => hn (hu s hs))

end
end MayerRatios
