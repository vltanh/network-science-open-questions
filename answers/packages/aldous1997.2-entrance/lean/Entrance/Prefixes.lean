module

public import Entrance.Filtration

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u κ : ℝ}

theorem tick_exp (h : DriverLaw μ B T c) {i : ℕ} (hc : 0 ≤ c i)
    (hu : 0 ≤ u) (θ : ℝ) :
    (∫ ω, Real.exp (-θ * tick (c i) (T ω i) u) ∂μ) =
      Real.exp (θ*u * (c i)^2) *
        ((1-Real.exp (-(u*c i))) * Real.exp (-θ*c i) + Real.exp (-(u*c i))) := by
  rcases hc.eq_or_lt with h0 | hp
  · simp [tick, ← h0]
  let S := {ω | u < T ω i}
  have hs : MeasurableSet S := measurableSet_lt measurable_const h.measurableT.eval
  have he : (fun ω => Real.exp (-θ * tick (c i) (T ω i) u)) = fun ω =>
      Real.exp (θ*u * (c i)^2) * (Real.exp (-θ*c i) +
        S.indicator (fun _ => 1-Real.exp (-θ*c i)) ω) := by
    funext ω
    by_cases hω : T ω i ≤ u
    · simp only [S, Set.indicator, Set.mem_ofPred_eq, not_lt.mpr hω, ↓reduceIte, add_zero,
        tick, hω, ← Real.exp_add]
      ring_nf
    · simp only [S, Set.indicator, Set.mem_ofPred_eq, lt_of_not_ge hω, ↓reduceIte, add_sub_cancel,
        tick, hω]
      ring_nf
  rw [he, integral_const_mul, integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_indicator hs, setIntegral_const, smul_eq_mul]
  have hS : μ.real S = Real.exp (-(u*c i)) := h.survival _ hp _ hu
  simp only [hS, integral_const, probReal_univ, one_smul]
  ring

theorem prefix_exp (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hu : 0 ≤ u) (m : ℕ) (θ : ℝ) :
    let d := fun i : Fin m => c i.val
    (∫ ω, Real.exp (-θ * jumpPrefix c T m ω u) ∂μ) =
      Real.exp (θ*u * ∑ i, (d i)^2) * trial d u (-θ) := by
  intro d
  let F (i : Fin m) (t : ℝ) := Real.exp (-θ * tick (d i) t u)
  have hF (i : Fin m) : Measurable (F i) :=
    (measurable_const.mul (measurable_tick _ _)).exp
  have hi := h.clocks.precomp (Fin.val_injective (n := m))
  have hprod := hi.integral_fun_prod_comp (fun _ => h.measurableT.eval.aemeasurable)
    (fun i => (hF i).aestronglyMeasurable)
  have he : (fun ω => Real.exp (-θ * jumpPrefix c T m ω u)) =
      (fun ω => ∏ i : Fin m, F i (T ω i)) := by
    funext ω
    change Real.exp (-θ * ∑ i ∈ range m, tick (c i) (T ω i) u) = _
    rw [← Fin.sum_univ_eq_sum_range, mul_sum, Real.exp_sum]
  rw [he, hprod, mul_sum, Real.exp_sum, trial, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => tick_exp h (hc i.val) hu θ

theorem signal_exp (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hu : 0 ≤ u) (hk : 0 ≤ κ) (m : ℕ) (θ : ℝ) :
    let d := fun i : Fin m => c i.val
    let X := signal (range m) c (Real.sqrt κ) B T
    (∫ ω, Real.exp (θ * X ω u) ∂μ) =
      Real.exp (κ*θ^2*u/2) * (Real.exp (θ*u * ∑ i, (d i)^2) * trial d u (-θ)) := by
  intro d X
  let F := fun ω => Real.exp ((-θ*Real.sqrt κ) * B ω u)
  let G := fun ω => Real.exp (-θ * jumpPrefix c T m ω u)
  have hF : Measurable F := (measurable_const.mul h.measurableB.eval).exp
  have hG : Measurable G :=
    (measurable_const.mul ((measurable_jumps (range m) c u).comp h.measurableT)).exp
  have hi : IndepFun F G μ := h.independent.comp
    (φ := fun (b : ℝ → ℝ) => Real.exp ((-θ*Real.sqrt κ) * b u))
    (ψ := fun (z : ℕ → ℝ) => Real.exp (-θ * jumps (range m) c z u))
    (measurable_const.mul (measurable_pi_apply u)).exp
    (measurable_const.mul (measurable_jumps (range m) c u)).exp
  have he : (fun ω => Real.exp (θ * X ω u)) = F * G := by
    funext ω
    change Real.exp (θ * -(Real.sqrt κ * B ω u + jumpPrefix c T m ω u)) =
      Real.exp ((-θ*Real.sqrt κ)*B ω u) * Real.exp (-θ * jumpPrefix c T m ω u)
    rw [← Real.exp_add]
    ring_nf
  have hb : (∫ ω, F ω ∂μ) = Real.exp (κ*θ^2*u/2) := by
    change mgf (fun ω => B ω u) μ (-θ*Real.sqrt κ) = _
    have hmgf := mgf_gaussianReal (h.brownian.hasLaw_eval ⟨u, hu⟩) (-θ*Real.sqrt κ)
    change mgf (fun ω => B ω u) μ _ = Real.exp (0 * _ + u * _ ^ 2/2) at hmgf
    rw [hmgf, mul_pow, Real.sq_sqrt hk]
    ring_nf
  rw [he, hi.integral_mul_eq_mul_integral hF.aestronglyMeasurable hG.aestronglyMeasurable,
    hb]
  exact congrArg (_ * ·) (prefix_exp h hc hu m θ)

theorem exp_integrable (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (hu : 0 ≤ u) (hk : 0 ≤ κ) (m : ℕ) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * signal (range m) c (Real.sqrt κ) B T ω u)) μ := by
  apply mgf_pos_iff.mp
  unfold mgf
  rw [signal_exp h hc hu hk m θ]
  refine mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (prod_pos fun i _ => ?_))
  have he : Real.exp (-(u*c i.val)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu (hc _)))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he) (Real.exp_pos _).le)
    (Real.exp_pos _)

omit [IsProbabilityMeasure μ] in
theorem prefix_upper (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (m : ℕ) (τ κ u : ℝ) (ω : Ω) :
    BddAbove (height B (jumpPrefix c T m) τ κ ω '' Set.Icc 0 u) := by
  let g := fun w => -(Real.sqrt κ * B ω w + τ*w - κ*w^2/2) + w * ∑ i ∈ range m, c i ^ 2
  have hg : Continuous g := by
    have hb := h.continuousB ω
    unfold g
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0:ℝ) u) hg.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  refine le_trans ?_ (hM (Set.mem_image_of_mem g hw))
  have hlow : -(w * ∑ i ∈ range m, c i ^ 2) ≤ jumpPrefix c T m ω w := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> linarith [hc i]
  unfold g height
  linarith

omit [IsProbabilityMeasure μ] in
theorem prefix_measurable (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hu : 0 ≤ u)
    (m : ℕ) (τ κ : ℝ) : Measurable (peak (height B (jumpPrefix c T m) τ κ) u) := by
  refine measurable_peak hu (prefix_upper h hc m τ κ u) ?_ ?_
  · intro w _
    have hJ : Measurable (fun ω => jumpPrefix c T m ω w) :=
      (measurable_jumps (range m) c w).comp h.measurableT
    exact ((((measurable_const.mul h.measurableB.eval).add measurable_const).sub
      measurable_const).add hJ).neg
  · intro ω w _
    have hb : Continuous (fun r => Real.sqrt κ * B ω r + τ*r - κ*r^2/2) := by
      have := h.continuousB ω
      fun_prop
    exact (hb.continuousWithinAt.add (jumps_right (range m) c (T ω) w)).neg

end Driver

/-- The exponential maximal estimate for finite prefixes of the limiting process.
See `lem:prefix-maximum`. -/
theorem prefixMaximum (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (s τ κ u : ℝ) (hk : 0 ≤ κ) (hu : 0 < u)
    (m : ℕ) (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) :
    μ.real {ω | s-δ < peak (height B (jumpPrefix c T m) τ κ) u ω} ≤
      prefixTest s τ κ c u θ δ m := by
  have _ := hδ
  let z := s - δ - |τ| * u - κ*u^2/2
  let X := Driver.signal (range m) c (Real.sqrt κ) B T
  have hsub : {ω | s-δ < peak (height B (jumpPrefix c T m) τ κ) u ω} ⊆
      Driver.crosses X z u := by
    rw [Driver.peak_event hu.le (Driver.prefix_upper h hc m τ κ u)]
    rintro ω ⟨w, hw, hw'⟩
    refine ⟨w, hw, ?_⟩
    have ht : -(τ*w) ≤ |τ| * u :=
      (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hw.1]; gcongr; exact hw.2)
    have hq : κ*w^2 ≤ κ*u^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 _) hk
    unfold height at hw'
    change z < -(Real.sqrt κ * B ω w + jumpPrefix c T m ω w)
    unfold z
    linarith
  have hmax := (Driver.signal_rising h hc (range m) (Real.sqrt κ)).maximal
    (z := z) hu.le (fun ω w _ => Driver.signal_right h _ _ ω w) hθ
    (Driver.exp_integrable h hc hu.le hk m θ)
  rw [Driver.signal_exp h hc hu.le hk m θ, ← mul_assoc, ← Real.exp_add] at hmax
  exact (measureReal_mono hsub).trans hmax

end Entrance
