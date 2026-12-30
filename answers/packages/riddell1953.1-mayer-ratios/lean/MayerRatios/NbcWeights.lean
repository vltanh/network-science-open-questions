module

public import MayerRatios.NbcBernoulli
public import MayerRatios.NbcClique

@[expose] public section

namespace MayerRatios.Nbc

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type}

def allEdges (V : Type) [Fintype V] : Finset (Sym2 V) := univ.filter fun e => ¬e.IsDiag

lemma allEdges_mem [Fintype V] {e : Sym2 V} : e ∈ allEdges V ↔ ¬e.IsDiag := by
  simp [allEdges]

lemma allEdges_loopless (V : Type) [Fintype V] : Loopless (allEdges V) :=
  fun _ he => allEdges_mem.mp he

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

def retention (f : Space d → ℝ) (x : ι → Space d) (e : Sym2 (Option ι)) :=
  -bondFactor f x e

lemma retention_mk (hf : Repulsive f) (x : ι → Space d) (u v : Option ι) :
    retention f x s(u,v) = f (pinned x u - pinned x v) := by
  rw [retention,bondFactor_mk hf.even,neg_neg]

lemma retention_nonneg (hf : Repulsive f) (x : ι → Space d) (e : Sym2 (Option ι)) :
    0 ≤ retention f x e := by
  rw [retention,bondFactor,neg_neg]
  exact hf.nonneg _

lemma retention_le (hf : Repulsive f) (x : ι → Space d) (e : Sym2 (Option ι)) :
    retention f x e ≤ 1 := by
  rw [retention,bondFactor,neg_neg]
  exact hf.le_one _

def coordinate (i : Fin d) (x : ι → Space d) (v : Option ι) := pinned x v i

lemma rising_iff (i : Fin d) (x : ι → Space d) (t : Tree ι) :
    Rising (coordinate i x) t ↔ ∀ j, 0 < t.increments x j i := by
  simp only [Rising,coordinate,Tree.increments,Pi.sub_apply,sub_pos,pinned,Option.elim_some]

variable [Fintype ι]

private lemma graph_sign (x : ι → Space d) (G : SimpleGraph (Option ι)) :
    (-1:ℝ)^Fintype.card ι * graphKernel f G x =
      (-1:ℝ)^(Fintype.card ι + #G.edgeFinset) * ∏ e ∈ G.edgeFinset, retention f x e := by
  have he (e) : bondFactor f x e = (-1 : ℝ) * retention f x e := by
    rw [retention,neg_one_mul,neg_neg]
  rw [graphKernel,pow_add,mul_assoc]
  simp only [he,prod_mul_distrib,prod_const]

private lemma graph_sum (f : Space d → ℝ) (x : ι → Space d) :
    (-1:ℝ)^Fintype.card ι * connectedKernel ι f x =
      ∑ F ∈ spanning (allEdges (Option ι)),
        (-1:ℝ)^(Fintype.card ι + #F) * ∏ e ∈ F, retention f x e := by
  rw [connectedKernel,mul_sum]
  refine sum_bij' (fun G _ => G.edgeFinset) (fun F _ => graph F) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    refine spanning_mem.mpr ⟨?_,?_⟩
    · intro e he
      exact allEdges_mem.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
    · rw [graph,coe_edgeFinset,fromEdgeSet_edgeSet]
      exact (mem_filter.mp hG).2
  · intro F hF
    exact mem_filter.mpr ⟨mem_univ _,(spanning_mem.mp hF).2⟩
  · intro G _
    rw [graph,coe_edgeFinset,fromEdgeSet_edgeSet]
  · intro F hF
    exact ((allEdges_loopless _).subset (spanning_mem.mp hF).1).edges
  · exact fun G _ => graph_sign x G

/-- The signed kernel is an average of counts of spanning sets without broken circuits. -/
lemma kernel_expectation {c : Option ι → ℝ} (hc : Function.Injective c)
    (f : Space d → ℝ) (x : ι → Space d) :
    (-1:ℝ)^Fintype.card ι * connectedKernel ι f x =
      ∑ H ∈ (allEdges (Option ι)).powerset,
        probability (retention f x) (allEdges (Option ι)) H * #(survivors c H) := by
  have hs (F) (h : F ∈ spanning (allEdges (Option ι))) : F ⊆ allEdges (Option ι) :=
    (spanning_mem.mp h).1
  rw [graph_sum,average (retention f x) _ (fun F => F)
    (fun F => (-1:ℝ)^(Fintype.card ι + #F)) hs]
  refine sum_congr rfl fun H hH => ?_
  have hh := mem_powerset.mp hH
  rw [← alternating_count hc ((allEdges_loopless _).subset hh)]
  congr 1
  refine sum_congr ?_ (fun _ _ => rfl)
  ext F
  simp only [mem_filter,spanning_mem]
  exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans hh,a.2⟩,a.1⟩⟩

private lemma increasing_sum (hf : Repulsive f) (i : Fin d) (x : ι → Space d) :
    (∑' t : Tree ι, ∏ j, if 0 < t.increments x j i then f (t.increments x j) else 0) =
      ∑ t : Tree ι with Rising (coordinate i x) t, (1:ℝ) * ∏ e ∈ t.mandatory, retention f x e := by
  rw [tsum_fintype,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases hr : Rising (coordinate i x) t
  · rw [ite_eq_left hr,one_mul,Tree.mandatory,prod_image t.parentBond_inj.injOn]
    refine prod_congr rfl fun j _ => ?_
    rw [ite_eq_left ((rising_iff i x t).mp hr j),retention_mk hf]
    rfl
  · rw [ite_eq_right hr]
    obtain ⟨j,hj⟩ := not_forall.mp (mt (rising_iff i x t).mpr hr)
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

/-- Averaging the same host law counts increasing trees with their full edge weights. -/
lemma increasing_expectation (hf : Repulsive f) (i : Fin d) (x : ι → Space d) :
    (∑' t : Tree ι, ∏ j, if 0 < t.increments x j i then f (t.increments x j) else 0) =
      ∑ H ∈ (allEdges (Option ι)).powerset, probability (retention f x) (allEdges (Option ι)) H
        * #(eligible (coordinate i x) H) := by
  have hs (t : Tree ι) (_ : t ∈ univ.filter (Rising (coordinate i x))) :
      t.mandatory ⊆ allEdges (Option ι) :=
    fun _ he => allEdges_mem.mpr (mandatory_loopless t _ he)
  rw [increasing_sum hf i x,average (retention f x) _ Tree.mandatory (fun _ => 1) hs]
  refine sum_congr rfl fun H _ => ?_
  have he : ((univ.filter (Rising (coordinate i x))).filter fun t => t.mandatory ⊆ H) =
      eligible (coordinate i x) H := by
    ext t
    simp [eligible_iff]
  rw [he,sum_const,nsmul_eq_mul,mul_one]

end
end MayerRatios.Nbc
