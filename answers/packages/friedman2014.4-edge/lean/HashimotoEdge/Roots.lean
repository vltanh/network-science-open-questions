module

public import HashimotoEdge.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

/-- Exterior roots of the scalar quadratic are real. See `lem:real`. -/
theorem reality (z : ℂ) (a b : ℝ) (hb : b < ‖z‖^2)
    (he : z^2 - (a:ℂ)*z + (b:ℂ) = 0) : z.im = 0 := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  rw [Complex.sq_norm, Complex.normSq_apply] at hb
  by_contra hn
  have ha : a = 2 * z.re := by
    apply mul_right_cancel₀ hn
    linarith
  rw [ha] at hr
  nlinarith

/-- Growing chains vanish at a limiting determinant zero. See `lem:compact`. -/
theorem compactification {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (T : Finset ι) (d : ι → ℕ) (l : ℕ → ι → ℕ)
    (z : ℕ → ℂ) (x : ℂ) (hx : ‖x‖ < 1) (hz : Tendsto z atTop (𝓝 x))
    (hf : ∀ i ∈ T, ∀ n, l n i = d i) (hu : ∀ i ∉ T, Tendsto (fun n => l n i) atTop atTop)
    (hr : ∀ n, (1 - H * Matrix.diagonal (fun i => z n ^ l n i)).det = 0) :
    (1 - H * Matrix.diagonal (fun i => if i ∈ T then x ^ d i else 0)).det = 0 := by
  have hw : Tendsto (fun n i => z n ^ l n i) atTop
      (𝓝 (fun i => if i ∈ T then x ^ d i else 0)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : i ∈ T
    · simpa only [ite_eq_left hi, hf i hi] using hz.pow (d i)
    rw [ite_eq_right hi]
    obtain ⟨r, hl, hu'⟩ := exists_between hx
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg x).trans hl.le) hu'
    refine squeeze_zero_norm' ?_ (hp.comp (hu i hi))
    filter_upwards [hz.norm.eventually_lt_const hl] with n hn
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn.le _
  have hc : Continuous (fun y : ι → ℂ => Matrix.diagonal y) := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp [h, continuous_apply, continuous_const]
  have hd : Continuous (fun y : ι → ℂ => (1 - H * Matrix.diagonal y).det) :=
    (continuous_const.sub (continuous_const.mul hc)).matrix_det
  apply tendsto_nhds_unique (hd.continuousAt.tendsto.comp hw)
  simp only [Function.comp_def, hr]
  exact tendsto_const_nhds

end HashimotoEdge
