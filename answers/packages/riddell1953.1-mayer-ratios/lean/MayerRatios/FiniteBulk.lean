module

public import MayerRatios.Boundary
public import MayerRatios.Volume

@[expose] public section

namespace MayerRatios.Finite

open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

private lemma bulk_term (hd : 0 < d) (hf : Repulsive f) (n : ℕ) :
    |mayer f (n+1)| * radius f^(n+1) =
    (rooted f n * (growth f)⁻¹^(n+1) / (n+1:ℝ)) / mass f := by
  have hp : 0 < mass f := hf.pos
  have hg : 0 < growth f := Real.exp_pos _
  have hu := zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1
  rw [mayer,abs_div,abs_mul,abs_pow,abs_neg,abs_of_pos hp,abs_of_nonneg hu,
    abs_of_pos (by positivity : 0 < (n+1:ℝ)),radius,mul_inv,mul_pow,pow_succ (mass f)⁻¹]
  field_simp
  rw [div_pow,one_pow]
  field_simp

/-- Summability of the bulk pressure up to and including the critical modulus. -/
lemma absoluteBulk {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Summable (fun n => |mayer f n| * radius f^n) ∧
      (∑' n, |mayer f n| * radius f^n) ≤ 2 / mass f := by
  obtain ⟨hs,hq⟩ := edgeSum hd hf
  have hp : 0 < mass f := hf.pos
  have h : HasSum (fun n => |mayer f n| * radius f^n)
      (edgePressure (rooted f) (growth f)⁻¹ / mass f) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,mayer,abs_zero,zero_mul,sub_zero]
    exact (hs.hasSum.div_const _).congr_fun (bulk_term hd hf)
  exact ⟨h.summable,h.tsum_eq.le.trans (div_le_div_of_nonneg_right hq hp.le)⟩

lemma gas_summable (a : ℕ → ℝ) (V : ℝ) (h : ∀ n, 0 ≤ a n ∧ a n ≤ V^n / n.factorial)
    (z : ℂ) : Summable (fun n => (a n : ℂ) * z^n) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (V*‖z‖)) (fun n => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h n).1,norm_pow,mul_pow,
    ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (h n).2 (by positivity)

lemma cluster_bound (hd : 0 < d) (hf : Repulsive f) {D : Set (Space d)}
    (hb : ∀ n, |clusterCoeff f D n| ≤ volume.real D * |mayer f n|)
    {z : ℂ} (hz : ‖z‖ ≤ radius f) :
    Summable (fun n => (clusterCoeff f D n : ℂ) * z^n) ∧
      ‖clusterSum f D z‖ ≤ 2*volume.real D / mass f := by
  obtain ⟨hs,ht⟩ := absoluteBulk hd hf
  have hv : 0 ≤ volume.real D := measureReal_nonneg
  have h (n : ℕ) : ‖(clusterCoeff f D n : ℂ) * z^n‖ ≤
      volume.real D * (|mayer f n| * radius f^n) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,← mul_assoc]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg z) hz n)
      (by positivity) (by positivity)
  have hc := Summable.of_norm_bounded (hs.mul_left (volume.real D)) h
  refine ⟨hc,(norm_tsum_le_tsum_norm hc.norm).trans ?_⟩
  refine (hc.norm.tsum_le_tsum h (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left ht hv).trans (le_of_eq (by ring))

end
end MayerRatios.Finite
