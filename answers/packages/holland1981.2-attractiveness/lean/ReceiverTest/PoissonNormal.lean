module

public import ReceiverTest.CharTaylor

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

instance poisson_probability (n : ℕ) (d : ℝ) : IsProbabilityMeasure (poissonRow n d) := by
  unfold poissonRow
  infer_instance

lemma poisson_char (n : ℕ) (d t : ℝ) :
    charFun ((poissonRow n d).map
      (fun Y => (poissonSum d Y - n*phi d)/Real.sqrt n)) t =
      (charFun (centeredLaw d) (t/Real.sqrt n))^n := by
  have he : (fun Y : Fin n → ℕ => (poissonSum d Y - n*phi d)/Real.sqrt n) =
      (fun Y => (∑ j, (D d (Y j)-phi d))/Real.sqrt n) := by
    funext Y
    simp [poissonSum,sum_sub_distrib]
  rw [he]
  exact char_product_sum _ (fun k : ℕ => D d k - phi d) (measurable_of_countable _) n _ _

private lemma poisson_power_error {n : ℕ} (hn : 0 < (n:ℝ)) (d v t C : ℝ)
    (hd : 0 < d) (hv : 0 < v) (ht : v*t^2 ≤ 2*n)
    (hc : ∃ b ≤ C, HasSum (fun k : ℕ => prob d k * |D d k - phi d|^3) b) :
    ‖(charFun (centeredLaw d) (t/Real.sqrt n))^n -
      (1 + (-(v:ℂ)*(t:ℂ)^2/2)/n)^n‖ ≤
       4*|t|^3*C/Real.sqrt n + |devianceVariance d-v| * t^2/2 := by
  let s := Real.sqrt n
  let u := t/s
  let T := fun r : ℝ => (1:ℂ)-(r:ℂ)*(u:ℂ)^2/2
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s^2 = n := Real.sq_sqrt hn.le
  have htu : u^2 = t^2/n := by rw [show u=t/s from rfl,div_pow,hs₂]
  have he : 1 + (-(v:ℂ)*(t:ℂ)^2/2)/n = T v := by
    unfold T
    rw [← Complex.ofReal_pow u,htu]
    push_cast
    ring
  have hw : ‖T v‖ ≤ 1 := by
    rw [show T v = ((1-v*u^2/2:ℝ):ℂ) by unfold T; push_cast; ring,Complex.norm_real,
      Real.norm_eq_abs,htu,abs_le]
    have h' : v*(t^2/n) ≤ 2 := by rw [← mul_div_assoc,div_le_iff₀ hn]; exact ht
    constructor <;> linarith [show 0 ≤ v*(t^2/n) by positivity]
  have herr := poisson_char_error d hd u C hc
  have herr' : ‖T (devianceVariance d) - T v‖ = |devianceVariance d-v| * u^2/2 := by
    rw [show T (devianceVariance d) - T v =
      ((-((devianceVariance d-v)*u^2/2):ℝ):ℂ) by unfold T; push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_div,abs_mul,abs_of_nonneg (sq_nonneg u)]
    norm_num
  have h₁ : ‖charFun (centeredLaw d) u - T v‖ ≤
      4*|u|^3*C + |devianceVariance d-v| * u^2/2 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (T (devianceVariance d)) _).trans
      (add_le_add herr herr'.le)
  rw [he]
  refine (pow_distance _ _ (norm_charFun_le_one _) hw n).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n))
  apply le_of_eq
  rw [← hs₂,Real.sqrt_sq hs.le]
  change s^2 * (4*|t/s|^3*C + |devianceVariance d-v| * (t/s)^2/2) =
    4*|t|^3*C/s + |devianceVariance d-v| * t^2/2
  rw [abs_div,abs_of_pos hs]
  field_simp

lemma poisson_char_limit (m : ℕ → ℕ) (d : ℕ → ℝ) (v : ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ d i)
    (hv : 0 < v) (hl : Tendsto (fun i => devianceVariance (d i)) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun i => charFun ((poissonRow (m i) (d i)).map
      (fun Y => (poissonSum (d i) Y - m i*phi (d i))/Real.sqrt (m i))) t) atTop
      (𝓝 (Complex.exp (-(v:ℂ)*(t:ℂ)^2/2))) := by
  obtain ⟨a,ha,hda⟩ := hd
  obtain ⟨C,_,hC⟩ := devianceThird a ha
  have hm' : Tendsto (fun i => (m i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h : Tendsto (fun i => 4*|t|^3*C/Real.sqrt (m i) +
      |devianceVariance (d i)-v| * t^2/2) atTop (𝓝 0) := by
    have h₁ := (Real.tendsto_sqrt_atTop.comp hm').const_div_atTop (4*|t|^3*C)
    have h₂ := (((hl.sub_const v).abs).mul_const (t^2)).div_const 2
    simpa only [Function.comp_apply,sub_self,abs_zero,zero_mul,zero_div,zero_add] using h₁.add h₂
  refine ((Complex.tendsto_one_add_div_pow_exp (-(v:ℂ)*(t:ℂ)^2/2)).comp hm).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hda,hm'.eventually (eventually_gt_atTop 0),
    hm'.eventually (eventually_ge_atTop (v*t^2/2))] with i hi hn ht
  rw [dist_comm,dist_eq_norm,poisson_char]
  exact poisson_power_error hn (d i) v t C (ha.trans_le hi) hv (by linarith) (hC _ hi)

/-- The centered independent column deviances obey a triangular central limit theorem. See `eq:independent`. -/
theorem independentNormal (m : ℕ → ℕ) (d : ℕ → ℝ) (v : ℝ)
    (hm : Tendsto m atTop atTop) (hd : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ d i)
    (hv : 0 < v) (hl : Tendsto (fun i => devianceVariance (d i)) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov (fun t =>
      (poissonRow (m i) (d i)).real {Y | poissonSum (d i) Y ≤ m i * phi (d i) + Real.sqrt (m i)*t})
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by
  exact normal_cdf_of_char (fun i => poissonRow (m i) (d i)) (fun i => poissonSum (d i))
    (fun i => m i * phi (d i)) (fun i => Real.sqrt (m i)) v
    (fun _ => measurable_of_countable _) (fun _ => Real.sqrt_nonneg _)
    ((hm.eventually (eventually_gt_atTop 0)).mono fun _ hn =>
      Real.sqrt_pos.mpr (by exact_mod_cast hn))
    hv (poisson_char_limit m d v hm hd hv hl)

end ReceiverTest
