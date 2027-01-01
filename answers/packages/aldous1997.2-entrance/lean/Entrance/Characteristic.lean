module

public import Entrance.Increments

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

open Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} {h κ : ℝ}

omit [IsProbabilityMeasure μ] in
theorem brownian_difference (H : DriverLaw μ B T c)
    (hh : 0 ≤ h) (j : ℕ) :
    HasLaw (fun ω => difference (B ω) h j) (gaussianReal 0 (NNReal.mk h hh)) μ := by
  let v := (j:ℝ)*h
  have hv : 0 ≤ v := by unfold v; positivity
  let t := NNReal.mk (v+h) (add_nonneg hv hh)
  let s := NNReal.mk v hv
  have hdist : nndist (t:ℝ) (s:ℝ) = NNReal.mk h hh := by
    ext
    rw [coe_nndist, Real.dist_eq]
    change |v+h-v| = h
    rw [add_sub_cancel_left, abs_of_nonneg hh]
  have hl := H.brownian.hasLaw_sub t s
  rw [← hdist]
  exact hl

omit [IsProbabilityMeasure μ] in
theorem brownian_independent (H : DriverLaw μ B T c) (hh : 0 ≤ h) (n : ℕ) :
    iIndepFun (fun (j : Fin n) ω => difference (B ω) h j) μ := by
  let t (j : Fin (n+1)) := NNReal.mk ((j.val:ℝ)*h) (by positivity)
  have ht : Monotone t := fun _ _ hj =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hj)) hh
  have he : (fun (j : Fin n) ω => difference (B ω) h j) =
      fun j ω => B ω (t j.succ) - B ω (t j.castSucc) := by
    funext j ω
    change B ω ((j.val:ℝ)*h+h) - B ω ((j.val:ℝ)*h) =
      B ω ((↑(j.val+1):ℝ)*h) - B ω ((j.val:ℝ)*h)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [he]
  exact H.brownian.hasIndepIncrements n t ht

def gaussianPhase (a h κ : ℝ) (j : ℕ) (x : ℝ) :=
  Complex.exp ((a:ℂ)*↑(-Real.sqrt κ*x+κ*area h j)*Complex.I)

theorem gaussianPhase_cont (a h κ : ℝ) (j : ℕ) : Continuous (gaussianPhase a h κ j) := by
  unfold gaussianPhase
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem gaussian_integral (H : DriverLaw μ B T c) (hh : 0 ≤ h) (hk : 0 ≤ κ)
    (a : ℝ) (j : ℕ) :
    (∫ ω, gaussianPhase a h κ j (difference (B ω) h j) ∂μ) =
      Complex.exp (((a:ℂ)*area h j*Complex.I - (h:ℂ)*(a:ℂ)^2/2)*κ) := by
  let t := -a*Real.sqrt κ
  let X ω := difference (B ω) h j
  have hX : Measurable X := H.measurableB.eval.sub H.measurableB.eval
  have he : (fun ω => gaussianPhase a h κ j (difference (B ω) h j)) = fun ω =>
      Complex.exp ((a:ℂ)*κ*area h j*Complex.I) * Complex.exp ((t:ℂ)*X ω*Complex.I) := by
    funext ω
    rw [← Complex.exp_add]
    unfold gaussianPhase t X
    push_cast
    ring_nf
  have hm : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) (μ.map X) :=
    (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) by fun_prop).aestronglyMeasurable
  have hl : μ.map X = gaussianReal 0 (NNReal.mk h hh) := (brownian_difference H hh j).map_eq
  rw [he, integral_const_mul, ← integral_map hX.aemeasurable hm, ← charFun_apply_real,
    hl, charFun_gaussianReal, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  have hs : (t:ℂ)^2 = (a:ℂ)^2 * κ := by
    rw [← Complex.ofReal_pow]
    unfold t
    rw [mul_pow, neg_sq, Real.sq_sqrt hk]
    push_cast
    rfl
  rw [hs]
  change _ + (_ * (↑(0:ℝ):ℂ) * _ - (h:ℂ) * _ / 2) = _
  rw [Complex.ofReal_zero]
  ring

omit [IsProbabilityMeasure μ] in
theorem brownian_product (H : DriverLaw μ B T c) (hh : 0 ≤ h) (hk : 0 ≤ κ)
    (a : Fin n → ℝ) :
    (∫ ω, wave a h (quadratic κ (B ω)) ∂μ) = Complex.exp (shape a h * κ) := by
  have he : (fun ω => wave a h (quadratic κ (B ω))) = fun ω =>
      ∏ j : Fin n, gaussianPhase (a j) h κ j (difference (B ω) h j) := by
    funext ω
    rw [wave, Complex.exp_sum]
    refine prod_congr rfl fun j _ => ?_
    have hq : difference (quadratic κ (B ω)) h j =
        -Real.sqrt κ * difference (B ω) h j + κ*area h j := by
      unfold difference quadratic area
      ring
    rw [hq, gaussianPhase]
  have hprod := (brownian_independent H hh n).integral_fun_prod_comp
    (fun j => (brownian_difference H hh j).aemeasurable)
    (fun j => (gaussianPhase_cont (a j) h κ j).aestronglyMeasurable)
  rw [he, hprod, shape, sum_mul, Complex.exp_sum]
  exact prod_congr rfl fun j _ => gaussian_integral H hh hk (a j) j

theorem prefix_characteristic (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hh : 0 ≤ h) (hk : 0 ≤ κ) (a : Fin n → ℝ) (τ : ℝ) (m : ℕ) :
    (∫ ω, wave a h (height B (jumpPrefix c T m) τ κ ω) ∂μ) = expression a h τ κ c m := by
  let F (b : ℝ → ℝ) := wave a h (quadratic κ b)
  let G (z : ℕ → ℝ) := ∏ i ∈ range m, pulse a h (c i) (z i)
  have hf : Measurable F := by
    refine (wave_measurable a h).comp (Measurable.of_eval fun w => ?_)
    unfold quadratic
    fun_prop
  have hg : Measurable G := (range m).measurable_fun_prod fun i _ =>
    (pulse_measurable a h (c i)).comp (measurable_pi_apply i)
  have he : (fun ω => wave a h (height B (jumpPrefix c T m) τ κ ω)) =
      fun ω => Complex.exp (gain a h * (-τ:ℝ)) * ((F ∘ B) * (G ∘ T)) ω :=
    funext fun ω => wave_height a h τ κ m c (B ω) (T ω)
  rw [he, integral_const_mul, H.independent.integral_comp_mul_comp
    H.measurableB.aemeasurable H.measurableT.aemeasurable hf.aestronglyMeasurable
    hg.aestronglyMeasurable]
  exact congrArg (_ * ·) (congrArg₂ (· * ·) (brownian_product H hh hk a)
    (pulse_product H hc a hh m))

omit [IsProbabilityMeasure μ] in
theorem prefix_path_measurable (H : DriverLaw μ B T c) (m : ℕ) (τ κ : ℝ) :
    Measurable (height B (jumpPrefix c T m) τ κ) := by
  apply Measurable.of_eval
  intro w
  exact ((((measurable_const.mul H.measurableB.eval).add measurable_const).sub
    measurable_const).add ((measurable_jumps (range m) c w).comp H.measurableT)).neg

omit [IsProbabilityMeasure μ] in
theorem sum_path_measurable (H : DriverLaw μ B T c) (τ κ : ℝ) :
    Measurable (height B (jumpSum c T) τ κ) := by
  apply Measurable.of_eval
  intro w
  exact ((((measurable_const.mul H.measurableB.eval).add measurable_const).sub
    measurable_const).add ((measurable_sum_at c w).comp H.measurableT)).neg

omit [MeasurableSpace Ω] in
theorem prefix_height_tendsto {ω : Ω} (hg : controlled c T ω)
    {φ : ℕ → ℕ} (hd : ∀ᶠ k : ℕ in atTop, ∀ w ∈ Set.Icc (0:ℝ) ((k:ℝ)+1),
      |jumpPrefix c T (φ k) ω w - jumpPrefix c T (jumpCut c k) ω w| ≤ scale k)
    (B : Ω → ℝ → ℝ) (τ κ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun k => height B (jumpPrefix c T (φ k)) τ κ ω w) atTop
      (𝓝 (height B (jumpSum c T) τ κ ω w)) := by
  have ht : Tendsto (fun k =>
      jumpPrefix c T (φ k) ω w - jumpPrefix c T (jumpCut c k) ω w) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ scale_sum.tendsto_atTop_zero
    filter_upwards [hd, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop w)]
      with k hk hkw
    rw [Real.norm_eq_abs]
    exact hk w ⟨hw, hkw.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hp := ht.add (cut_limit hg hw)
  simp only [sub_add_cancel, zero_add] at hp
  exact (tendsto_const_nhds.add hp).neg

omit [MeasurableSpace Ω] in
theorem wave_tendsto {X : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}
    (ht : ∀ w, 0 ≤ w → Tendsto (fun k => X k w) atTop (𝓝 (Y w)))
    (a : Fin n → ℝ) (hh : 0 ≤ h) :
    Tendsto (fun k => wave a h (X k)) atTop (𝓝 (wave a h Y)) := by
  unfold wave
  refine (tendsto_finsetSum _ fun i _ => ?_).cexp
  exact (((ht _ (by positivity)).sub (ht _ (by positivity))).ofReal.const_mul _).mul_const _

theorem limit_characteristic (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i ^ 3)) (hg : ∀ ω, controlled c T ω)
    (hh : 0 ≤ h) (hk : 0 ≤ κ) (a : Fin n → ℝ) (τ : ℝ) :
    Tendsto (expression a h τ κ c) atTop
      (𝓝 (∫ ω, wave a h (height B (jumpSum c T) τ κ ω) ∂μ)) := by
  refine tendsto_def.mpr ?_
  intro U hU
  change ∀ᶠ m in atTop, expression a h τ κ c m ∈ U
  by_contra hfail
  obtain ⟨ρ, hρ, hρ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  let φ := ρ ∘ jumpCut c
  have ht : Tendsto (fun k => ∫ ω, wave a h (height B (jumpPrefix c T (φ k)) τ κ ω) ∂μ)
      atTop (𝓝 (∫ ω, wave a h (height B (jumpSum c T) τ κ ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun _ =>
      ((wave_measurable a h).comp (prefix_path_measurable H _ _ _)).aestronglyMeasurable)
        (integrable_const _) (fun _ => Eventually.of_forall fun _ => (wave_norm _ _ _).le) ?_
    filter_upwards [cut_ae H hc hs (φ := φ) (fun k => hρ.id_le _)] with ω hω
    exact wave_tendsto (fun _ hw => prefix_height_tendsto (hg ω) hω B τ κ hw) a hh
  obtain ⟨k,hk'⟩ := (ht.eventually hU).exists
  rw [prefix_characteristic H hc hh hk] at hk'
  exact hρ' (jumpCut c k) hk'

end ProfileLaw

end Entrance
