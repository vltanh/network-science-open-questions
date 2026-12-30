module

public import CycleVariance.Maxima

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleVariance



/-- The square of a sum bounds the common cross moment from below. See `lem:lower`. -/
theorem lowerChannel {A I : Type} [Fintype A] [Fintype I]
    (p : A → ℝ) (x : A → I → ℝ) (r m : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hd : (Fintype.card I : ℝ) = r+1)
    (hr : 1 < r) (hv : ∀ i, ∑ a, p a * (x a i)^2 = 1)
    (hm : ∀ i j, i ≠ j → ∑ a, p a * x a i * x a j = m) :
    -1 ≤ r*m := by
  have hh (i j : I) : ∑ a, p a * x a i * x a j = m + if i=j then 1-m else 0 := by
    by_cases h : i = j
    · subst j
      simpa [sq,← mul_assoc] using hv i
    · simp [h,hm i j h]
  have hs : (∑ a, p a * (∑ i, x a i)^2) =
      (r+1)*(1+r*m) := by
    simp only [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have haux (i : I) : ∑ a, ∑ j, p a * (x a i * x a j) = 1+r*m := by
      rw [sum_comm]
      simp only [← mul_assoc,hh,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hd]
      simp
      ring
    simp only [haux,sum_const,card_univ,nsmul_eq_mul,hd]
  have ht : 0 ≤ (r+1)*(1+r*m) := by
    rw [← hs]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  nlinarith [show 0 ≤ 1+r*m from nonneg_of_mul_nonneg_right ht (by linarith)]

/-- The transverse eigenvalue products stay inside the unit interval. See `lem:stable`. -/
theorem stable (r a b : ℝ) (hr : 1 < r) (ha : |r*a| ≤ 1)
    (hb : |r*b| ≤ 1) :
    |r*a*b| ≤ 1/r ∧ 0 < 1-r*a*b := by
  have hr' : 0 < r := by linarith
  have h : |r*a*b| ≤ 1/r := by
    rw [le_div_iff₀ hr']
    have hs := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    simp only [abs_mul,abs_of_pos hr'] at hs ⊢
    linarith
  have : 1/r < 1 := by rw [div_lt_iff₀ hr']; linarith
  exact ⟨h,sub_pos.mpr ((le_abs_self _).trans_lt (h.trans_lt this))⟩

/-- A product of two first derivatives can be absorbed into the loss. See `lem:absorb`. -/
theorem absorb (u v a b t c g z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hg : 0 ≤ g) (ha : a^2 ≤ g*u) (hb : b^2 ≤ g*v)
    (hs : g*t ≤ 1) (hz : z ≤ -u-v+|a*b| * t-c*t^2) :
    z ≤ -(u+v)/2-c*t^2 := by
  have ha' := mul_nonneg hg hu
  have h₁ : 2*|a*b| ≤ g*(u+v) := by
    rw [abs_mul]
    nlinarith [ha',sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  linarith [mul_le_mul_of_nonneg_right h₁ ht,
    mul_le_mul_of_nonneg_right hs (add_nonneg hu hv)]

/-- The cycle series equals the logarithm of the transverse determinant factor. See `thm:log`. -/
theorem logKernel {I J : Type} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (r : ℝ) (hr : 1 < r)
    (hf : ∀ i, |r*f i| ≤ 1) (hg : ∀ j, |r*g j| ≤ 1) :
    HasSum (fun k : ℕ => r^(k+1) / (2*(k+1 : ℝ)) *
      profile f (k+1) * profile g (k+1)) (-Real.log (channels f g r)/2) := by
  have hr' : 0 < r := by linarith
  have h (i : I) (j : J) := stable r (f i) (g j) hr (hf i) (hg j)
  have hs (i : I) (j : J) := Real.hasSum_pow_div_log_of_abs_lt_one
    ((h i j).1.trans_lt (show 1/r < 1 by rw [div_lt_iff₀ hr']; linarith))
  have ha (i : I) : HasSum
      (fun k : ℕ => ∑ j, (r*f i*g j)^(k+1) / (k+1 : ℝ))
      (∑ j, -Real.log (1-r*f i*g j)) := hasSum_sum (fun j _ => hs i j)
  have hb : HasSum
      (fun k : ℕ => ∑ i, ∑ j, (r*f i*g j)^(k+1) / (k+1 : ℝ))
      (∑ i, ∑ j, -Real.log (1-r*f i*g j)) := hasSum_sum (fun i _ => ha i)
  have hlog : Real.log (channels f g r) = ∑ i, ∑ j, Real.log (1-r*f i*g j) := by
    unfold channels
    rw [Real.log_prod (fun i _ => prod_ne_zero_iff.mpr (fun j _ => (h i j).2.ne'))]
    exact sum_congr rfl fun i _ => Real.log_prod (fun j _ => (h i j).2.ne')
  rw [hlog]
  simp only [sum_neg_distrib] at hb
  apply (hb.div_const 2).congr_fun
  intro k
  simp only [profile,Finset.mul_sum,Finset.sum_mul,mul_pow,div_eq_mul_inv]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_inv_rev]
  ring

/-- The product of two Poisson likelihood ratios has the exponential kernel. See `lem:pois`. -/
theorem poisson (m x y : ℝ) :
    HasSum (fun k : ℕ => mass m k * likelihood m x k * likelihood m y k)
      (Real.exp (m*x*y)) := by
  have hS : HasSum (fun k : ℕ => (m*(1+x)*(1+y))^k / k.factorial)
      (Real.exp (m*(1+x)*(1+y))) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [NormedSpace.expSeries_apply_eq_div] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (m*(1+x)*(1+y)))
  have he : Real.exp (m*x*y) = (Real.exp (-m)*Real.exp (-m*x)*Real.exp (-m*y)) *
      Real.exp (m*(1+x)*(1+y)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [he]
  apply (hS.mul_left _).congr_fun
  intro k
  simp only [mass, likelihood, mul_pow]
  ring

end CycleVariance
