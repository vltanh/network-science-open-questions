module

public import MayerRatios.FrontExteriorAverage

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

open Shore

namespace Exterior

variable {d : ℕ} {f a b : Space d → ℝ} {L M R : ℝ} {z : ℂ}

lemma bound_average (hf : Repulsive f) (hb : Field b)
    (hr : 0 ≤ R) (hm : 0 < M) (hml : M ≤ L) (hz : ‖z‖ ≤ 1)
    (h : ∀ Y : Scene d, ‖grand f (damp f Y a) z‖ ≤ R * M ^ Y.1) :
    ‖average f a b L z‖ ≤ R * Real.exp (M * ∫ y, b y) := by
  have hL := hm.trans_le hml
  have ht : Integrable (fun Y => (M/L)^Y.1) (ensemble f b L) := by
    refine Process.observable_int hf hb hL.le (M := 1) (measurable_const.pow size_meas) ?_
    intro Y
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one hL).mpr hml)
  have hp (Y : Scene d) : ‖marked f a L Y z‖ ≤ R * (M/L)^Y.1 := by
    rw [marked,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
    calc
      _ ≤ (1/L)^Y.1 * (R * M^Y.1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hL.le) _)
          (h Y) (norm_nonneg _) (by positivity)
      _ = _ := by rw [div_pow,one_pow,div_pow]; ring
  refine (norm_integral_le_of_norm_le (ht.const_mul R) (Eventually.of_forall hp)).trans ?_
  have h₀ (Y : Scene d) : damp f Y (fun _ => 0) = fun _ => 0 := by
    funext y
    simp [damp]
  have he := marked_part hf emptyField hb hL hm.le hml
  simp only [h₀, partZero hf, mul_one, zero_add] at he
  rw [integral_const_mul,he]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [integral_const_mul] using (partRange hf (hb.times hm.le)).2) hr

end Exterior

/-- Integrating over an extra field costs at most an exponential in its total mass. -/
theorem exterior {d : ℕ} {f a b : Space d → ℝ} (hf : Repulsive f)
    (ha : Field a) (hb : Field b) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {R M : ℝ} (hr : 0 ≤ R) (hm : 0 < M)
    (h : ∀ Y : Scene d, ‖grand f (damp f Y a) z‖ ≤ R * M ^ Y.1) :
    ‖grand f (a+b) z‖ ≤ R * Real.exp (M * ∫ y, b y) := by
  have hL : 0 < M+1 := by positivity
  have hz' : z ∈ ball (0:ℂ) (M+1) := mem_ball_zero_iff.mpr (by linarith)
  rw [← Exterior.average_eq hf ha hb hL hz']
  exact Exterior.bound_average hf hb hr hm (le_add_of_nonneg_right zero_le_one) hz h

end
end MayerRatios.Front
