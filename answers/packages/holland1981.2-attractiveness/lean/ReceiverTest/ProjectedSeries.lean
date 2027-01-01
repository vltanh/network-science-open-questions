module

public import ReceiverTest.ProjectedMoments

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Projection

def seriesTerm (f : ℕ → ℝ) (j k : ℕ) (d : ℝ) :=
  Real.exp (-d) * d^k / (k+j).factorial * f (k+j)

lemma series_majorant (f : ℕ → ℝ) (j k : ℕ) (B d : ℝ) (hb : 1 ≤ B)
    (hd : 0 ≤ d) (hdb : d ≤ B) :
    ‖seriesTerm f j k d‖ ≤ Real.exp B * ‖prob B (k+j) * f (k+j)‖ := by
  have hB : 0 < B := by linarith
  have hp : 0 ≤ Real.exp (-d) * d^k / ↑(k+j).factorial := by positivity
  have hk := prob_nonneg B hB (k+j)
  rw [seriesTerm,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg hk,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [prob,← mul_div_assoc,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
    ((pow_le_pow_left₀ hd hdb _).trans (pow_le_pow_right₀ hb (Nat.le_add_right _ _)))
    (by positivity) (by positivity)

lemma series_continuous (f : ℕ → ℝ) (j : ℕ) (B : ℝ) (hb : 1 ≤ B)
    (hs : Summable (fun k : ℕ => prob B k * f k)) :
    ContinuousOn (fun d => ∑' k, seriesTerm f j k d) (Set.Icc 0 B) := by
  have h := ((summable_nat_add_iff j).mpr hs).norm.mul_left (Real.exp B)
  exact continuousOn_tsum (f := seriesTerm f j)
    (fun k => by unfold seriesTerm;fun_prop) h
    (fun k d hd => series_majorant f j k B d hb hd.1 hd.2)

lemma series_div (f : ℕ → ℝ) (j : ℕ) (hz : ∀ k < j, f k = 0)
    (d z : ℝ) (hd : 0 < d) (hs : HasSum (fun k : ℕ => prob d k * f k) z) :
    HasSum (fun k => seriesTerm f j k d) (z/d^j) := by
  rw [← hasSum_nat_add_iff' j, sum_eq_zero (fun k hk => by rw [hz k (mem_range.mp hk),mul_zero]),
    sub_zero] at hs
  refine (hs.div_const (d^j)).congr_fun fun k => ?_
  rw [seriesTerm,prob,pow_add]
  field_simp

lemma series_limit (f : ℕ → ℝ) (j : ℕ) (hz : ∀ k < j, f k = 0)
    (g : ℝ → ℝ) (hs : ∀ d, 0 < d → HasSum (fun k : ℕ => prob d k * f k) (g d)) :
    Tendsto (fun d => g d / d^j) (𝓝[>] (0:ℝ)) (𝓝 (f j / j.factorial)) := by
  have h := series_continuous f j 1 le_rfl (hs 1 one_pos).summable
  have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝[Set.Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,Icc_mem_nhdsGT one_pos⟩
  have h₁ := (h 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp h₀
  have h₂ : ∑' k, seriesTerm f j k 0 = f j/j.factorial := by
    rw [tsum_eq_single 0]
    · simp [seriesTerm,div_eq_mul_inv,mul_comm]
    intro k hk
    simp [seriesTerm,zero_pow hk]
  rw [h₂] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (series_div f j hz d _ hd (hs d hd)).tsum_eq

end Projection

end ReceiverTest
