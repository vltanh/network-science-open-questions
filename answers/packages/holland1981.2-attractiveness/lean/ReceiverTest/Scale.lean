module

public import ReceiverTest.DyadMean
public import ReceiverTest.PoissonVariance

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {x : Odds} {b : ℕ → ℝ} {P : Rows}

def displacement (x : Odds) (n : ℕ) := Real.sqrt n * (phi (degree x n)-1)

lemma sqrt_growth : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma displacement_identity (x : Odds) (n : ℕ) (t : ℝ) :
    (n:ℝ) + Real.sqrt n * (displacement x n+t) =
      n * phi (degree x n) + Real.sqrt n*t := by
  rw [displacement,mul_add,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

lemma degree_scale [∀ n, IsProbabilityMeasure (P n)] (hc : comparable x b) (hl : coupled x b P) :
    Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop ↔
    Tendsto (fun n => degree x n/Real.sqrt n) atTop atTop := by
  obtain ⟨C,hC,h⟩ := degreeComparison x b P hc hl
  constructor
  · intro hg
    refine tendsto_atTop_mono' atTop ?_ (hg.atTop_div_const hC)
    filter_upwards [h] with n hn
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hC).mpr
      (by rw [mul_comm]; exact hn.2.1)) (Real.sqrt_nonneg _)
  · intro hg
    refine tendsto_atTop_mono' atTop ?_ (hg.atTop_div_const hC)
    filter_upwards [h] with n hn
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hC).mpr
      (by rw [mul_comm]; exact hn.1)) (Real.sqrt_nonneg _)

lemma critical_scale [∀ n, IsProbabilityMeasure (P n)] (hc : comparable x b) (hl : coupled x b P)
    {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n => degree x n/Real.sqrt n) atTop (𝓝 a) := by
  obtain ⟨C,hC,h₁⟩ := degreeComparison x b P hc hl
  let B := C*(a+1)
  have hB : 0 < B := by unfold B; positivity
  have hz := sqrt_growth.const_div_atTop (C*(B+B^2))
  apply h.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [h₁,eventually_ge_atTop 1,h.eventually_lt_const (show a < a+1 by linarith)]
    with n hn hn₁ hn₂
  have hp : 0 < n := hn₁
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have hs : 0 < Real.sqrt n := by positivity
  have hb : degree x n ≤ B*Real.sqrt n := by
    refine hn.1.trans ?_
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hs).mp hn₂).le hC.le
  have hsq := pow_le_pow_left₀ (degree_pos hc hp).le hb 2
  rw [mul_pow,Real.sq_sqrt hn₀.le] at hsq
  have hroot : Real.sqrt n ≤ (n:ℝ) := by nlinarith [Real.sq_sqrt hn₀.le]
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  apply hn.2.2.trans
  rw [div_le_iff₀ hn₀,mul_assoc C]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hsq,hb,mul_le_mul_of_nonneg_left hroot hB.le]) hC.le

lemma scale_to_degree {x : Odds}
    (h : Tendsto (fun n => degree x n/Real.sqrt n) atTop atTop) :
    Tendsto (degree x) atTop atTop := by
  refine (h.atTop_mul_atTop₀ sqrt_growth).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity)

lemma critical_to_degree {x : Odds} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n => degree x n/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (degree x) atTop atTop := by
  refine (h.pos_mul_atTop ha sqrt_growth).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity)

lemma bias_coefficient (hd : Tendsto (degree x) atTop atTop) :
    Tendsto (fun n => degree x n*(phi (degree x n)-1)) atTop (𝓝 (1/6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hd.const_div_atTop 2)
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  let d := degree x n
  have hp : 0 < d := hn
  rw [Real.norm_eq_abs,show d*(phi d-1)-1/6=d*(phi d-1-1/(6*d)) by field_simp,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (poissonExpansion d hp).1 hp.le).trans_eq (by field_simp; rfl)

lemma displacement_ratio {n : ℕ} (hd : 0 < degree x n) (hn : 0 < n) :
    displacement x n = degree x n*(phi (degree x n)-1)/(degree x n/Real.sqrt n) := by
  unfold displacement
  field_simp

lemma displacement_pos (hd : Tendsto (degree x) atTop atTop) :
    ∀ᶠ n in atTop, 0 < displacement x n := by
  filter_upwards [(bias_coefficient hd).eventually_const_lt (by norm_num : (0:ℝ) < 1/6),
    hd.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hi hn hn₀
  rw [displacement_ratio hn hn₀]
  exact div_pos hi (by positivity)

lemma displacement_iff (hd : Tendsto (degree x) atTop atTop) :
    Tendsto (displacement x) atTop (𝓝 0) ↔
      Tendsto (fun n => degree x n/Real.sqrt n) atTop atTop := by
  have hb := bias_coefficient hd
  constructor
  · intro hs
    have hv : Tendsto (displacement x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs,displacement_pos hd⟩
    have ht := hb.pos_mul_atTop (by norm_num : (0:ℝ) < 1/6) (tendsto_inv_nhdsGT_zero.comp hv)
    refine ht.congr' ?_
    filter_upwards [displacement_pos hd,hd.eventually_gt_atTop 0,eventually_gt_atTop 0]
      with n hn hp hi
    change _ * (displacement x n)⁻¹ = _
    rw [← div_eq_mul_inv,div_eq_iff hn.ne',displacement_ratio hp hi,
      mul_div_cancel₀ _ (by positivity : degree x n/Real.sqrt n ≠ 0)]
  · intro h
    refine (hb.div_atTop h).congr' ?_
    filter_upwards [hd.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hn hi
    exact (displacement_ratio hn hi).symm

end ReceiverTest
