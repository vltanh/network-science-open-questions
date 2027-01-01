module

public import Entrance.Mesh

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

variable {n : ℕ} {h y : ℝ}

def area (h : ℝ) (j : ℕ) := h * ((j:ℝ)*h + h/2)

def gain (a : Fin n → ℝ) (h : ℝ) : ℂ := ∑ j, (a j:ℂ)*h*Complex.I

def shape (a : Fin n → ℝ) (h : ℝ) : ℂ :=
  ∑ j, ((a j:ℂ)*area h j*Complex.I - (h:ℂ)*(a j:ℂ)^2/2)

def factor (a : Fin n → ℝ) (h y : ℝ) : ℂ :=
  Complex.exp (gain a h * (y:ℂ)^2) * (1 + ∑ j,
    (cell y ((j.val:ℝ)*h) h : ℂ) * (Complex.exp (-(a j:ℂ)*y*Complex.I)-1))

theorem factor_continuous (a : Fin n → ℝ) (h : ℝ) : Continuous (factor a h) := by
  unfold factor cell
  fun_prop

theorem factor_zero (a : Fin n → ℝ) (h : ℝ) : factor a h 0 = 1 := by
  simp [factor]

theorem shape_nonpos (a : Fin n → ℝ) (hh : 0 ≤ h) : (shape a h).re ≤ 0 := by
  simp only [shape, Complex.re_sum]
  refine sum_nonpos fun j _ => ?_
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

theorem gaussian_norm (a : Fin n → ℝ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ‖Complex.exp (shape a h * y)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (shape_nonpos a hh) hy

theorem gain_norm (a : Fin n → ℝ) (h r : ℝ) : ‖Complex.exp (gain a h * r)‖ = 1 := by
  simp [Complex.norm_exp, gain]

theorem cell_sum (h y : ℝ) (n : ℕ) :
    (∑ j : Fin n, cell y ((j.val:ℝ)*h) h) = 1 - Real.exp (-((n:ℝ)*h*y)) := by
  let f (j : ℕ) := Real.exp (-((j:ℝ)*h*y))
  have he j : cell y ((j:ℕ)*h) h = f j - f (j+1) := by
    simp [cell, f, add_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => cell y ((j:ℝ)*h) h)]
  simp_rw [he, sum_range_sub']
  simp [f]

theorem factor_norm (a : Fin n → ℝ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ‖factor a h y‖ ≤ 1 := by
  let p j := cell y ((j:ℕ)*h) h
  let z (j : Fin n) := Complex.exp (-(a j:ℂ)*y*Complex.I)
  have hz (j : Fin n) : ‖z j‖ = 1 := by simp [z, Complex.norm_exp]
  have hp (j : Fin n) : 0 ≤ p j := cell_nonneg hy hh _
  let r := Real.exp (-((n:ℝ)*h*y))
  have he : 1 + ∑ j : Fin n, (p j:ℂ)*(z j-1) = r + ∑ j : Fin n, (p j:ℂ)*z j := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    rw [← Complex.ofReal_sum]
    unfold p r
    rw [cell_sum]
    push_cast
    ring
  rw [factor, norm_mul, ← Complex.ofReal_pow, gain_norm, one_mul, he]
  refine (norm_add_le _ _).trans ?_
  have hr : 0 ≤ r := (Real.exp_pos _).le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  refine le_trans (add_le_add le_rfl (norm_sum_le _ _)) ?_
  have hn (j : Fin n) : ‖(p j:ℂ)*z j‖ = p j := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp j)]
  simp_rw [hn]
  unfold p r
  rw [cell_sum]
  linarith

private def remainder (z : ℂ) (y : ℝ) : ℂ :=
  if y = 0 then z^2/2 else (Complex.exp (z*y)-1-z*y)/(y:ℂ)^2

private theorem expand (z : ℂ) (y : ℝ) :
    Complex.exp (z*y) = 1 + z*y + (y:ℂ)^2*remainder z y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy
    rw [remainder, ite_eq_right hy]
    field_simp
    ring

private theorem remainder_bound (z : ℂ) (y : ℝ) :
    ‖remainder z y - z^2/2‖ ≤ ‖z‖^3 * |y| * Real.exp ‖z*y‖ := by
  by_cases hy : y = 0
  · simp [remainder, hy]
  have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z*y) 3
  norm_num [sum_range_succ, Nat.factorial] at h
  have he : (y:ℂ)^2 * (remainder z y - z^2/2) =
      Complex.exp (z*y) - (1+z*y+(z*y)^2/2) := by
    rw [expand]
    ring
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (pow_ne_zero 2 hy'))
  rw [← norm_mul, he]
  refine h.trans ?_
  simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact le_of_eq (by ring)

private theorem remainder_cont (z : ℂ) : ContinuousAt (remainder z) 0 := by
  have hm : Tendsto (fun y : ℝ => ‖z‖^3 * |y| * Real.exp ‖z*y‖) (𝓝 0) (𝓝 0) := by
    have he : Continuous (fun y : ℝ => ‖z‖^3 * |y| * Real.exp ‖z*y‖) := by fun_prop
    simpa using he.tendsto 0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have he : remainder z 0 = z^2/2 := by simp [remainder]
  rw [he]
  exact squeeze_zero (fun _ => norm_nonneg _) (remainder_bound z) hm

private def rise (v h y : ℝ) :=
  remainder (-(v:ℂ)) y - remainder (-((v:ℂ)+h)) y

private def spin (a y : ℝ) := remainder (-(a:ℂ)*Complex.I) y

private def source (a v h y : ℝ) :=
  rise v h y * (-(a:ℂ)*Complex.I) + h * spin a y + y * rise v h y * spin a y

private theorem source_cont (a v h : ℝ) : ContinuousAt (source a v h) 0 := by
  have hr : ContinuousAt (rise v h) 0 := (remainder_cont _).sub (remainder_cont _)
  have hs : ContinuousAt (spin a) 0 := remainder_cont _
  exact ((hr.mul continuousAt_const).add (continuousAt_const.mul hs)).add
    (((Complex.continuous_ofReal.continuousAt).mul hr).mul hs)

private theorem source_zero (a v h : ℝ) :
    source a v h 0 = a*(↑h:ℂ)*(v+h/2:ℂ)*Complex.I - (h:ℂ)*(a:ℂ)^2/2 := by
  simp [source, rise, spin, remainder, mul_pow, Complex.I_sq]
  ring

private theorem term_expand (a v h y : ℝ) :
    (cell y v h : ℂ) * (Complex.exp (-(a:ℂ)*y*Complex.I)-1) =
      (y:ℂ)^2 * (-(a:ℂ)*h*Complex.I) + (y:ℂ)^3 * source a v h y := by
  have he : (cell y v h : ℂ) = (h:ℂ)*y + (y:ℂ)^2*rise v h y := by
    unfold cell
    push_cast
    rw [show -((v:ℂ)*y) = -(v:ℂ)*y by ring,
      show -(((v:ℂ)+h)*y) = -((v:ℂ)+h)*y by ring, expand, expand]
    unfold rise
    ring
  have hf : Complex.exp (-(a:ℂ)*y*Complex.I)-1 =
      -(a:ℂ)*Complex.I*y+(y:ℂ)^2 * spin a y := by
    rw [show -(a:ℂ)*y*Complex.I=-(a:ℂ)*Complex.I*y by ring, expand]
    unfold spin
    ring
  rw [he, hf, source]
  ring

private def totalSource (a : Fin n → ℝ) (h y : ℝ) :=
  ∑ j, source (a j) ((j.val:ℝ)*h) h y

private theorem total_cont (a : Fin n → ℝ) (h : ℝ) : ContinuousAt (totalSource a h) 0 :=
  tendsto_finsetSum univ fun _ _ => source_cont _ _ _

private theorem total_zero (a : Fin n → ℝ) (h : ℝ) :
    totalSource a h 0 = shape a h := by
  apply sum_congr rfl
  intro i _
  rw [source_zero, area]
  push_cast
  ring

private theorem factor_expand (a : Fin n → ℝ) (h y : ℝ) :
    factor a h y = Complex.exp (gain a h * (y:ℂ)^2) *
      (1 + (y:ℂ)^2 * (-gain a h + y*totalSource a h y)) := by
  unfold factor
  congr 2
  simp_rw [term_expand]
  rw [gain, totalSource, mul_add, sum_add_distrib, mul_sum, mul_sum, ← sum_neg_distrib, mul_sum]
  simp_rw [neg_mul, mul_neg]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

private def errorTerm (a : Fin n → ℝ) (h y : ℝ) : ℂ :=
  let D := gain a h
  let R := totalSource a h y
  let S := shape a h
  let E := remainder D (y^2)
  R - S + y * (E + (D + (y:ℂ)^2*E)*(-D + y*R)) - (y:ℂ)^3 * remainder S (y^3)

private theorem error_cont (a : Fin n → ℝ) (h : ℝ) : ContinuousAt (errorTerm a h) 0 := by
  have h₁ : ContinuousAt (fun y : ℝ => remainder (gain a h) (y^2)) 0 :=
    (remainder_cont (gain a h)).comp_of_eq (continuousAt_id.pow 2) (by simp)
  have h₂ : ContinuousAt (fun y : ℝ => remainder (shape a h) (y^3)) 0 :=
    (remainder_cont (shape a h)).comp_of_eq (continuousAt_id.pow 3) (by simp)
  have h₃ := total_cont a h
  have h₄ : ContinuousAt (fun y : ℝ => (y:ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  exact ((h₃.sub continuousAt_const).add (h₄.mul (h₁.add
    ((continuousAt_const.add ((h₄.pow 2).mul h₁)).mul (continuousAt_const.add (h₄.mul h₃)))))).sub
    ((h₄.pow 3).mul h₂)

private theorem error_identity (a : Fin n → ℝ) (h y : ℝ) :
    factor a h y - Complex.exp (shape a h * (↑(y^3):ℂ)) = (y:ℂ)^3 * errorTerm a h y := by
  rw [factor_expand, ← Complex.ofReal_pow, expand, expand]
  unfold errorTerm
  push_cast
  ring

/-- The compensation cancels the quadratic term of each clock factor.
The cubic coefficient is the exponent of the Gaussian increment law. -/
theorem factor_error (a : Fin n → ℝ) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Set.Ico (0:ℝ) δ,
      ‖factor a h y - Complex.exp (shape a h * (↑(y^3):ℂ))‖ ≤ ε*y^3 := by
  have he : errorTerm a h 0 = 0 := by simp [errorTerm, total_zero]
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (error_cont a h) ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hb := hsmall (x := y) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; exact hy.2)
  rw [he, dist_zero_right] at hb
  rw [error_identity, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1,
    mul_comm]
  exact mul_le_mul_of_nonneg_right hb.le (pow_nonneg hy.1 _)

end ProfileLaw

end Entrance
