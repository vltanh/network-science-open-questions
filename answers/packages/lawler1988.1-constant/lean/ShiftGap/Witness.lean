module

public import ShiftGap.Bound

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem atom (f : ℝ → ℝ) (x c : ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem int_witness (f : ℝ → ℝ) : Integrable f witness :=
  integrable_add_measure.mpr
    ⟨integrable_add_measure.mpr ⟨atom _ _ _, atom _ _ _⟩, atom _ _ _⟩

theorem eval_witness (f : ℝ → ℝ) : (∫ x, f x ∂witness) =
    1/10 * f (-Real.sqrt 5) + 4/5 * f 0 + 1/10 * f (Real.sqrt 5) := by
  unfold witness
  rw [integral_add_measure (integrable_add_measure.mpr
      ⟨atom _ _ _, atom _ _ _⟩) (atom _ _ _),
    integral_add_measure (atom _ _ _) (atom _ _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/10),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4/5), smul_eq_mul]

theorem prob_witness : IsProbabilityMeasure witness := by
  constructor
  simp only [witness, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  norm_num

theorem norm_witness : Normalized witness := by
  refine ⟨int_witness _, int_witness _, ?_, ?_⟩
  · rw [eval_witness]; ring
  · rw [eval_witness, neg_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num

theorem abs_pair (v : ℝ) : |5-v| + |5+v| = 2 * max 5 |v| := by
  rcases le_total v (-5) with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ 5-v), abs_of_nonpos (by linarith : 5+v ≤ 0),
      abs_of_nonpos (by linarith : v ≤ 0), max_eq_right (by linarith)]
    ring
  rcases le_total v 5 with e|e
  · rw [abs_of_nonneg (by linarith : 0 ≤ 5-v), abs_of_nonneg (by linarith : 0 ≤ 5+v),
      max_eq_left (abs_le.mpr ⟨h,e⟩)]
    ring
  rw [abs_of_nonpos (by linarith : 5-v ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 5+v),
    abs_of_nonneg (by linarith : 0 ≤ v), max_eq_right e]
  ring

/-- The shift cost of the symmetric example is the larger of two affine functions of the absolute shift. See `lem:witness`. -/
theorem witness_formula (c : ℝ) :
    cost witness c = max (4/5 + Real.sqrt 5 / 25 * |c|) (9 * Real.sqrt 5 / 25 * |c|) := by
  let := prob_witness
  have zero : ∀ x, kernel c x x = 0 := by simp [kernel]
  have comm : ∀ x y, kernel c x y = kernel c y x := by
    intro x y
    unfold kernel
    rw [abs_sub_comm]
  rw [cost, integral_prod _ (int_kernel norm_witness c)]
  simp only [eval_witness, zero]
  rw [comm 0 (-Real.sqrt 5), comm 0 (Real.sqrt 5), comm (-Real.sqrt 5) (Real.sqrt 5)]
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have e := abs_pair (2 * Real.sqrt 5 * c)
  rw [abs_mul (2 * Real.sqrt 5), abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 5)] at e
  unfold kernel
  rw [show (-Real.sqrt 5 + c)^2 - (0 + c)^2 = 5 - 2*Real.sqrt 5*c by linarith only [h],
    show (Real.sqrt 5 + c)^2 - (0 + c)^2 = 5 + 2*Real.sqrt 5*c by linarith only [h],
    show (Real.sqrt 5 + c)^2 - (-Real.sqrt 5 + c)^2 = 4*Real.sqrt 5*c by ring,
    abs_mul (4*Real.sqrt 5), abs_of_nonneg (by positivity : 0 ≤ 4*Real.sqrt 5)]
  rcases le_total 5 (2*Real.sqrt 5*|c|) with a|a
  · rw [max_eq_right a] at e
    rw [max_eq_right (by linarith only [a] : 4/5 + Real.sqrt 5 / 25 * |c| ≤
        9 * Real.sqrt 5 / 25 * |c|)]
    linarith only [e]
  · rw [max_eq_left a] at e
    rw [max_eq_left (by linarith only [a] : 9 * Real.sqrt 5 / 25 * |c| ≤
        4/5 + Real.sqrt 5 / 25 * |c|)]
    linarith only [e]

theorem root_five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem upper_square : (9 * Real.sqrt 5 / 25)^2 = (4/5)^2 + (Real.sqrt 5 / 25)^2 := by
  linarith only [root_five]

/-- The symmetric law attains the displayed simultaneous bound. See `thm:example`. -/
theorem sharp_witness :
    IsProbabilityMeasure witness ∧ Normalized witness ∧
      Bounds witness (9 * Real.sqrt 5 / 25) ∧
      ∀ u : ℝ, Bounds witness u → 9 * Real.sqrt 5 / 25 ≤ u := by
  refine ⟨prob_witness, norm_witness, ⟨by positivity, ?_⟩, ?_⟩
  · intro c
    rw [witness_formula, max_le_iff]
    constructor
    · have := rad_pos c
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, rad_sq, upper_square, ← sq_abs c]
      linarith only [sq_nonneg (4/5 * |c| - Real.sqrt 5 / 25)]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_sq_le_sq _ (rad_pos c).le
      rw [sq_abs, rad_sq]
      linarith
  · intro u b
    have e : radius (Real.sqrt 5 / 20) = 9 * Real.sqrt 5 / 20 := by
      apply (sq_eq_sq₀ (rad_pos _).le (by positivity)).mp
      rw [rad_sq]
      linarith only [root_five]
    have h := b.2 (Real.sqrt 5 / 20)
    rw [witness_formula, e, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt 5 / 20)] at h
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 9 * Real.sqrt 5 / 20)
    linarith only [(max_le_iff.mp h).1, root_five]

end ShiftGap
