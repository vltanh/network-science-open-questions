module

public import MayerRatios.ShoreFieldRange
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Shore.Fields

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n : ℕ} {f v h : Space d → ℝ}

/-- The selected label carries h in place of the background field v. -/
def marked (f v h : Space d → ℝ) {n : ℕ} (i : Fin n) (Y : Fin n → Space d) :=
  (∏ j, if j = i then h (Y j) else v (Y j)) * boltzmann f Y

lemma marked_meas (hf : Repulsive f) (hv : Measurable v) (hh : Measurable h) (i : Fin n) :
    Measurable (marked f v h i) := by
  refine (Finset.measurable_prod _ fun j _ => ?_).mul (boltzmann_meas hf _)
  by_cases hj : j = i
  · simp only [hj,ite_true]
    exact hh.comp (measurable_pi_apply i)
  simp only [hj,ite_false]
  exact hv.comp (measurable_pi_apply j)

lemma marked_int (hf : Repulsive f) (hv : Field v) (hh : Field h) (i : Fin n) :
    Integrable (marked f v h i) volume := by
  have hw := line_field hv hh (zero_le_one' ℝ)
  refine (weighted_int hf hw n).mono' (marked_meas hf hv.meas hh.meas i).aestronglyMeasurable
    (.of_forall fun Y => ?_)
  rw [marked,Real.norm_eq_abs,abs_mul,abs_prod,abs_of_nonneg (Canon.boltzmann_range hf Y).1]
  refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_))
    (Canon.boltzmann_range hf Y).1
  rw [line,one_mul]
  split
  · rw [abs_of_nonneg (hh.nonneg _)]
    exact le_add_of_nonneg_left (hv.nonneg _)
  rw [abs_of_nonneg (hv.nonneg _)]
  exact le_add_of_nonneg_right (hh.nonneg _)

lemma marked_abs (hf : Repulsive f) (hv : Field v) (hh : Field h)
    {s t : ℝ} (ht : |s| ≤ t) (i : Fin n) (Y : Fin n → Space d) :
    |marked f (line v h s) h i Y| ≤ marked f (line v h t) h i Y := by
  rw [marked,marked,abs_mul,abs_prod,abs_of_nonneg (Canon.boltzmann_range hf Y).1]
  refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_))
    (Canon.boltzmann_range hf Y).1
  split
  · exact (abs_of_nonneg (hh.nonneg _)).le
  exact line_abs hv hh ht _

lemma marked_eq (f v h : Space d → ℝ) (i : Fin n) (Y : Fin n → Space d) :
    marked f v h i Y = ((∏ j ∈ univ.erase i, v (Y j)) * h (Y i)) * boltzmann f Y := by
  rw [marked,← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl]
  congr 2
  exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

lemma weighted_derivative (f v h : Space d → ℝ) (Y : Fin n → Space d) (t : ℝ) :
    HasDerivAt (fun s => weighted f (line v h s) Y)
      (∑ i, marked f (line v h t) h i Y) t := by
  simp only [marked_eq,← sum_mul]
  have hd := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => line v h s (Y i))
    (f' := fun i => h (Y i)) (fun i _ => by
      simpa only [line,one_mul] using!
        ((hasDerivAt_id' t).mul_const (h (Y i))).const_add (v (Y i)))
  simp only [smul_eq_mul] at hd
  exact hd.mul_const _

/-- Differentiate over labelled configurations using a locally uniform product majorant. -/
lemma integral_derivative (hf : Repulsive f) (hv : Field v) (hh : Field h)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    HasDerivAt (fun s => ∫ Y : Fin n → Space d, weighted f (line v h s) Y)
      (∑ i : Fin n, ∫ Y, marked f (line v h t) h i Y) t := by
  have hn : Set.Icc (-(t+1)) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hl := line_field hv hh ht
  have hb := line_field hv hh (show 0 ≤ t+1 by positivity)
  rw [← integral_finsetSum _ (fun i _ => marked_int hf hl hh i)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s Y => weighted f (line v h s) Y)
    (F' := fun s Y => ∑ i : Fin n, marked f (line v h s) h i Y)
    (bound := fun Y => ∑ i, marked f (line v h (t+1)) h i Y) hn
    (.of_forall fun s => (weighted_meas hf (line_meas hv hh s) n).aestronglyMeasurable)
    (weighted_int hf hl n)
    (Finset.measurable_sum _ (fun i _ => marked_meas hf hl.meas hh.meas i)).aestronglyMeasurable
    (.of_forall fun Y s hs => ?_)
    (integrable_finsetSum _ fun i _ => marked_int hf hb hh i)
    (.of_forall fun Y s _ => weighted_derivative f v h Y s)).2
  rw [Real.norm_eq_abs]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    marked_abs hf hv hh (abs_le.mpr hs) i Y)

end
end MayerRatios.Shore.Fields
