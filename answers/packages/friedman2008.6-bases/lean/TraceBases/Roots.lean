module

public import TraceBases.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceBases

/-- Odd branching locates the threshold and its critical case. See `lem:threshold`. -/
theorem threshold (p : ℕ) (hp : 2 ≤ p) :
    let q := 2*p-1
    let L := firstRank q
    2 ≤ L ∧ (2*L-3)^2 ≤ q ∧ q < (2*L-1)^2 ∧
    ((2*L-3)^2 = q ↔ ∃ j : ℕ, j^2 = q) ∧ (3 ≤ p → L < p) := by
  let q := 2*p-1
  have hq : q + 1 = 2*p := by unfold q; omega
  have h₁ : 1 ≤ q.sqrt := Nat.le_sqrt.mpr (by omega)
  change 2 ≤ firstRank q ∧ _
  dsimp [firstRank]
  refine ⟨by omega, Nat.le_sqrt'.mp (by omega), Nat.sqrt_lt'.mp (by omega), ?_, ?_⟩
  · constructor
    · exact fun h => ⟨_,h⟩
    rintro ⟨j, hj⟩
    have he : j*j = q := by rw [← pow_two]; exact hj
    have hs : q.sqrt = j := by rw [← he, Nat.sqrt_eq]
    have ho : j % 2 = 1 := by
      have h : (j*j) % 2 = 1 := by omega
      rw [Nat.mul_mod] at h
      by_contra hne
      have : j % 2 = 0 := by omega
      simp [this] at h
    have hl : 2 * ((q.sqrt + 1) / 2 + 1) - 3 = j := by omega
    rw [hl, hj]
  · intro h
    have ht : q.sqrt < 2*p-3 := Nat.sqrt_lt'.mpr (by
      have he : 2*p-3 + 3 = 2*p := by omega
      nlinarith [show 3 ≤ 2*p-3 by omega])
    unfold q at ht
    omega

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

/-- Partial fractions and the positive outer coefficient. See `lem:cheb`. -/
theorem chebyshev (q x : ℝ) (hq : 1 < q) (hx : q < x^2) :
    1 < (x^2-1)/(x^2-q) ∧
    ∀ z : ℝ, (1-z^2) = -(1-x*z)*(1-q/x*z)/q +
      (x^2-1)/(x^2-q)*(1-q/x*z) +
      ((q/x)^2-1)/((q/x)^2-q)*(1-x*z) := by
  have h1 : 0 < q := by linarith
  have h2 : x ≠ 0 := by rintro rfl; norm_num at hx; linarith
  have h3 : x^2-q ≠ 0 := sub_ne_zero.mpr hx.ne'
  have h4 : (q/x)^2-q = -(x^2-q)*q/x^2 := by field_simp; ring
  refine ⟨(one_lt_div (by linarith : 0 < x^2-q)).mpr (by linarith), fun z => ?_⟩
  rw [h4]
  field_simp
  ring

end TraceBases
