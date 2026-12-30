module

public import MayerRatios.Vary
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Variation.Flux

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f g h : Space d → ℝ}

lemma blend_meas (hf : Repulsive f) (hg : Repulsive g) (t : ℝ) :
    Measurable (blend f g t) :=
  hf.meas.add (measurable_const.mul (hg.meas.sub hf.meas))

variable [Fintype ι]

def pairs (ι : Type) [Fintype ι] := (⊤ : SimpleGraph (Option ι)).edgeFinset

lemma pivot_meas (hf : Measurable f) (hh : Measurable h) (e : Sym2 (Option ι)) :
    Measurable (pivot f h e) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun G _ => ?_)
  by_cases he : e ∈ G.edgeFinset
  · simp only [he,ite_true]
    exact (hh.comp ((pinned_meas _).sub (pinned_meas _))).neg.mul
      (Finset.measurable_prod _ fun _ _ =>
        (hf.comp ((pinned_meas _).sub (pinned_meas _))).neg)
  · simp only [he,ite_false]
    exact measurable_const

lemma signed_meas (hf : Measurable f) :
    Measurable (fun x : ι → Space d => (-1:ℝ)^Fintype.card ι * connectedKernel ι f x) :=
  measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_prod _ fun _ _ =>
      (hf.comp ((pinned_meas _).sub (pinned_meas _))).neg)

omit [Fintype ι] in
private lemma bond_deriv (x : ι → Space d) (t : ℝ) (e : Sym2 (Option ι)) :
    HasDerivAt (fun s => bondFactor (blend f g s) x e) (bondFactor (g-f) x e) t := by
  let z := pinned x e.out.1 - pinned x e.out.2
  simpa only [bondFactor,blend,z,Pi.sub_apply,one_mul] using!
    (((hasDerivAt_id' t).mul_const (g z - f z)).const_add (f z)).neg

private lemma graph_deriv (x : ι → Space d) (t : ℝ) (G : SimpleGraph (Option ι)) :
    HasDerivAt (fun s => graphKernel (blend f g s) G x)
      (∑ e ∈ pairs ι, if e ∈ G.edgeFinset then
        bondFactor (g-f) x e * ∏ a ∈ G.edgeFinset.erase e, bondFactor (blend f g t) x a
        else 0) t := by
  have hs : G.edgeFinset ⊆ pairs ι := SimpleGraph.edgeFinset_mono le_top
  rw [sum_ite_mem,inter_eq_right.mpr hs]
  have h := HasDerivAt.fun_finsetProd (u := G.edgeFinset)
    (f := fun e s => bondFactor (blend f g s) x e) (f' := bondFactor (g-f) x)
    (fun e _ => bond_deriv x t e)
  simp only [smul_eq_mul] at h
  convert! h using 1
  exact sum_congr rfl (fun e _ => mul_comm _ _)

lemma signed_deriv (x : ι → Space d) (t : ℝ) :
    HasDerivAt (fun s => (-1:ℝ)^Fintype.card ι * connectedKernel ι (blend f g s) x)
      (∑ e ∈ pairs ι, pivot (blend f g t) (g-f) e x) t := by
  unfold pivot
  rw [← mul_sum,sum_comm]
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum
    (A := fun G s => graphKernel (blend f g s) G x) (fun G _ => graph_deriv x t G))

/-- One uniform majorant for a marked graph throughout an open neighborhood of the segment. -/
def bound (g : Space d → ℝ) (x : ι → Space d) :=
  ∑ G ∈ connectedGraphs ι, (3:ℝ)^G.edgeFinset.card * |graphKernel g G x|

lemma bound_int (hg : Repulsive g) (ι : Type) [Fintype ι] :
    Integrable (bound (ι := ι) g) volume :=
  integrable_finsetSum _ fun G hG => ((connectedIntegrable _ hg).1 G hG).abs.const_mul _

omit [Fintype ι] in
private lemma factor_le (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {t : ℝ} (ht : t ∈ Set.Icc (-2:ℝ) 2) (x : ι → Space d) (e : Sym2 (Option ι)) :
    |bondFactor (blend f g t) x e| ≤ 3 * |bondFactor g x e| ∧
    |bondFactor (g-f) x e| ≤ 3 * |bondFactor g x e| := by
  let z := pinned x e.out.1 - pinned x e.out.2
  simp only [bondFactor,blend,Pi.sub_apply,abs_neg]
  change |f z + t * (g z - f z)| ≤ 3 * |g z| ∧ |g z - f z| ≤ 3 * |g z|
  rw [abs_of_nonneg (hg.nonneg z),abs_of_nonneg (sub_nonneg.mpr (hfg z))]
  have hp := hf.nonneg z
  have hq := hg.nonneg z
  have hr := sub_nonneg.mpr (hfg z)
  have h₁ := mul_le_mul_of_nonneg_right ht.1 hr
  have h₂ := mul_le_mul_of_nonneg_right ht.2 hr
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

lemma pivot_le (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {t : ℝ} (ht : t ∈ Set.Icc (-2:ℝ) 2) (x : ι → Space d) (e : Sym2 (Option ι)) :
    |pivot (blend f g t) (g-f) e x| ≤ bound g x := by
  rw [pivot,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun G _ => ?_)
  split_ifs with he
  · rw [← sdiff_singleton_eq_erase,← prod_update_of_mem he,abs_prod]
    unfold graphKernel
    rw [abs_prod]
    calc
      _ ≤ ∏ j ∈ G.edgeFinset, 3 * |bondFactor g x j| := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
        by_cases hj : j = e
        · subst j
          rw [Function.update_self]
          exact (factor_le hf hg hfg ht x e).2
        · rw [Function.update_of_ne hj]
          exact (factor_le hf hg hfg ht x j).1
      _ = _ := by rw [prod_mul_distrib,prod_const]
  · rw [abs_zero]
    positivity

def signed (ι : Type) [Fintype ι] (f : Space d → ℝ) :=
  ∫ x : ι → Space d, (-1:ℝ)^Fintype.card ι * connectedKernel ι f x

lemma signed_eq (ι : Type) [Fintype ι] (hf : Repulsive f) :
    signed ι f = (Fintype.card ι).factorial * raw f (Fintype.card ι) := by
  unfold signed
  simp_rw [← Test.constant]
  rw [Test.norm_kernel _ hf Test.unit_gate,Test.gated_one,raw]
  ring

lemma derivative (ι : Type) [Fintype ι] (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => signed ι (blend f g s))
      (∑ e ∈ pairs ι, ∫ x, pivot (blend f g t) (g-f) e x) t := by
  have hn : Set.Icc (-2:ℝ) 2 ∈ 𝓝 t :=
    Icc_mem_nhds (lt_of_lt_of_le (by norm_num) ht.1) (lt_of_le_of_lt ht.2 (by norm_num))
  have hm (s : ℝ) (e : Sym2 (Option ι)) :=
    pivot_meas (blend_meas hf hg s) (hg.meas.sub hf.meas) e
  have hi (e : Sym2 (Option ι)) : Integrable (pivot (blend f g t) (g-f) e) volume := by
    refine (bound_int hg ι).mono' (hm t e).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact pivot_le hf hg hfg (mem_of_mem_nhds hn) x e
  rw [← integral_finsetSum _ (fun e _ => hi e)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => (-1:ℝ)^Fintype.card ι * connectedKernel ι (blend f g s) x)
    (F' := fun s x => ∑ e ∈ pairs ι, pivot (blend f g s) (g-f) e x)
    (bound := fun x => ∑ _e ∈ pairs ι, bound g x) hn
    (.of_forall fun s => (signed_meas (blend_meas hf hg s)).aestronglyMeasurable)
    ((connectedIntegrable ι (blend_repulsive hf hg hfg ht)).2.const_mul _)
    (Finset.measurable_sum _ (fun e _ => hm t e)).aestronglyMeasurable
    (.of_forall fun x s hs => ?_)
    (integrable_finsetSum _ fun _ _ => bound_int hg ι)
    (.of_forall fun x s _ => signed_deriv x s)).2
  rw [Real.norm_eq_abs]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun e _ => pivot_le hf hg hfg hs x e)

end
end MayerRatios.Variation.Flux
