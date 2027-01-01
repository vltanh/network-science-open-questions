module

public import ReceiverTest.ColumnTelescope
public import ReceiverTest.PoissonTotal

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

private lemma cubic_exp {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |z|^3 ≤ 48*r^3 * Real.exp (|z|/(2*r)) := by
  have h := Real.pow_div_factorial_le_exp (|z|/(2*r)) (by positivity) 3
  norm_num [Nat.factorial] at h
  field_simp at h
  linarith

private lemma shift_exp {n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hl : 4*Real.log n ≤ r) {z : ℝ} (hz : r^2/2 ≤ |z|) :
    Real.exp (|z|/(2*r)) ≤ Real.exp (|z|/r) / n := by
  have hn' : (0:ℝ) < n := by positivity
  have h₁ : Real.log n ≤ |z|/(2*r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl hr.le]
  have h₂ : (n:ℝ) ≤ Real.exp (|z|/(2*r)) := (Real.log_le_iff_le_exp hn').mp h₁
  rw [le_div_iff₀ hn']
  exact (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add];congr 1;ring)

lemma truncation {n : ℕ} {d r : ℝ} (hn : 0 < n) (hr : 0 < r) (he : r^2 = d)
    (hl : 4*Real.log n ≤ r) (k : ℕ) :
    |extendedRem d (k-d) - rem d (k-d)| ≤
      288/(r*n) * Real.exp (|(k:ℝ)-d|/r) := by
  have hd := he ▸ sq_pos_of_pos hr
  by_cases hz : |(k:ℝ)-d| ≤ d/2
  · rw [extendedRem_inner hz,sub_self,abs_zero]
    positivity
  have h₀ : |rem d (k-d)| ≤ 2*|(k:ℝ)-d|^3/d^2 := by
    rw [rem,add_sub_cancel]
    exact (devianceTaylor k d (Nat.cast_nonneg _) hd).2.2
  calc
    _ ≤ 6*|(k:ℝ)-d|^3/d^2 := by
      refine (abs_sub _ _).trans ?_
      exact (add_le_add (remainder_bound hd (k-d)) h₀).trans_eq (by ring)
    _ ≤ 6*(48*r^3*(Real.exp (|(k:ℝ)-d|/r)/n))/d^2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
      exact (cubic_exp hr _).trans (mul_le_mul_of_nonneg_left
        (shift_exp hn hr hl (by rw [he];exact le_of_not_ge hz)) (by positivity))
    _ = _ := by rw [← he];field_simp;norm_num

lemma quadratic_integral (d : ℝ) (hd : 0 < d) :
    Integrable (fun k : ℕ => ((k:ℝ)-d)^2) (poissonMeasure d.toNNReal) ∧
    (∫ k : ℕ, ((k:ℝ)-d)^2 ∂poissonMeasure d.toNNReal) = d := by
  have h := (central_moments d hd).1
  constructor
  · rw [integrable_poissonMeasure_iff,Real.coe_toNNReal _ hd.le]
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
    exact h.summable
  · rw [integral_poissonMeasure,Real.coe_toNNReal _ hd.le]
    simp only [smul_eq_mul]
    exact h.tsum_eq

lemma poisson_remainder (d : ℝ) (hd : 0 < d) :
    Integrable (fun k : ℕ => rem d (k-d)) (poissonMeasure d.toNNReal) ∧
    (∫ k : ℕ, rem d (k-d) ∂poissonMeasure d.toNNReal) = phi d - 1 := by
  obtain ⟨h₁,h₂⟩ := deviance_integral d hd
  obtain ⟨h₃,h₄⟩ := quadratic_integral d hd
  have h₅ : Integrable (fun k : ℕ => ((k:ℝ)-d)^2/d) (poissonMeasure d.toNNReal) :=
    h₃.div_const _
  simp only [rem,add_sub_cancel]
  refine ⟨h₁.sub h₅,?_⟩
  rw [integral_sub h₁ h₅,integral_div,h₂,h₄,div_self hd.ne']

variable {n : ℕ}

lemma poisson_column (x : Fin n → ℝ) (b : ℝ) (hx : ∀ i, 0 < x i) (j : Fin n) :
    HasLaw (fun w : Draws n => ∑ i, counts w (i,j))
      (poissonMeasure (∑ i, x i).toNNReal) (experiment x b) :=
  (matrix_cols x (fun i => (hx i).le) j).comp
    (show HasLaw counts (matrixLaw x) (experiment x b) from
      ⟨(measurable_of_countable _).aemeasurable, counts_law x b⟩)

lemma Control.poisson_bias {x : Fin n → ℝ} {b C r : ℝ} (h : Control x b C r)
    (hl : 4*Real.log n ≤ r) (j : Fin n) :
    |(∫ w, mixtureValue x b j ∅ w ∂experiment x b) - (phi (∑ i, x i)-1)| ≤
      288*budget C*r/n := by
  let Y := fun w : Draws n => ∑ i, counts w (i,j)
  let d := ∑ i, x i
  have he (w) : mixed x b j ∅ univ w = (Y w:ℝ)-d := by
    simp [mixed,summand,poissonInput,Y,d,sum_sub_distrib]
  have hm := poisson_column x b (fun i => (h.hx i).1) j
  obtain ⟨h₁,h₂⟩ := poisson_remainder d h.dpos
  have h₃ : Integrable (fun w => rem d (Y w-d)) (experiment x b) := hm.integrable_comp h₁
  have h₄ : (∫ w, rem d (Y w-d) ∂experiment x b) = phi d-1 :=
    (hm.integral_comp h₁.aestronglyMeasurable).trans h₂
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hr := h.rpos
  have hp := budget_pos C
  have hs := MeanBound.scale (h.mixed_exp j ∅ univ) (288/(r*n)) (by positivity)
  have ht := hs.absolute (g := fun w => mixtureValue x b j ∅ w - rem d (Y w-d)) (by
    intro w
    rw [mixtureValue,he]
    exact truncation h.hn hr h.total hl (Y w))
  rw [integral_sub (h.mixture_integrable j ∅) h₃,h₄] at ht
  refine ht.2.trans ?_
  field_simp
  nlinarith [h.hr]

end ColumnCenter

end ReceiverTest
