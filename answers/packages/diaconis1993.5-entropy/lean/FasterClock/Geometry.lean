module

public import FasterClock.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FasterClock



/-- Weighted inner product estimate. See `lem:cauchy`. -/
theorem cauchy {ι : Type} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i * g i)^2 ≤ mass w f * mass w g := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i)*f i)
    (fun i => Real.sqrt (w i)*g i)
  have e (i : ι) : Real.sqrt (w i)*f i*(Real.sqrt (w i)*g i) = w i*f i*g i := by
    rw [show w i*f i*g i = Real.sqrt (w i)^2*f i*g i by rw [Real.sq_sqrt (hw i)]]
    ring
  simp only [e, mul_pow, Real.sq_sqrt (hw _)] at h
  exact h

/-- A change of speed preserves the required centered energy bound. See `lem:center`. -/
theorem centering {ι : Type} [Fintype ι] (w m f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, m i ≤ 1) (hc : ∑ i, w i * m i * f i = 0) :
    av w m * mass w f ≤ mass w f - (av w f)^2 := by
  let u := fun i => w i * (1-m i)
  have hu (i) : 0 ≤ u i := mul_nonneg (hw i) (sub_nonneg.mpr (hb i))
  have ha : mass u (fun _ => 1) = 1-av w m := by
    simp only [mass, u, av, one_pow, mul_one, mul_sub, sum_sub_distrib, h₁]
  have he : (∑ i, u i * 1 * f i) = av w f := by
    simp only [av, u, mul_one, mul_sub, sub_mul, sum_sub_distrib, hc, sub_zero]
  have h := cauchy u (fun _ => 1) f hu
  rw [ha, he] at h
  have hm₁ : 0 ≤ 1-av w m := by
    rw [← ha]; exact sum_nonneg fun i _ => mul_nonneg (hu i) (sq_nonneg _)
  have hm₂ : mass u f ≤ mass w f := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i)
      (sub_le_self _ (hm i))) (sq_nonneg _)
  linarith [h.trans (mul_le_mul_of_nonneg_left hm₂ hm₁)]

/-- A pointwise Sobolev inequality on an interval with terminal cost. See `lem:budget`. -/
theorem scalarBudget (h k : ℝ → ℝ) (hk : Continuous k)
    (hd : ∀ t, HasDerivAt h (k t) t) (a t b : ℝ) (ha : a ≤ t) (hb : t ≤ b) :
    h t ^ 2 ≤ budget h k a b := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let F := fun x => h x ^ 2 + k x ^ 2
  let G := fun x => -(2*h x*k x)
  have cf : Continuous F := (hh.pow 2).add (hk.pow 2)
  have cg : Continuous G := (((continuous_const.mul hh).mul hk).neg)
  have d (x : ℝ) : HasDerivAt (fun y => -(h y ^ 2)) (G x) x := by
    convert ((hd x).pow 2).neg using 1
    simp [G]
  have i : (∫ x in t..b, G x) = -(h b ^ 2) - -(h t ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (cg.intervalIntegrable t b)
  have m : (∫ x in t..b, G x) ≤ ∫ x in t..b, F x :=
    intervalIntegral.integral_mono_on hb (cg.intervalIntegrable t b)
      (cf.intervalIntegrable t b) fun x _ => by
        dsimp [F,G]; nlinarith [sq_nonneg (h x + k x)]
  have p : 0 ≤ ∫ x in a..t, F x := intervalIntegral.integral_nonneg_of_forall ha
    (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
  change h t ^ 2 ≤ h b ^ 2 + ∫ x in a..b, F x
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable a t)
     (cf.intervalIntegrable t b)]
  linarith

/-- Integrated spectral cost. See `lem:identity`. -/
theorem identity (l c a b : ℝ) :
    profile l c b + (∫ t in a..b, loss l c t) = profile l c a := by
  have d (t : ℝ) : HasDerivAt (fun x => -profile l c x) (loss l c t) t := by
    have h := (((hasDerivAt_id' t).const_mul (-2*l)).exp.const_mul ((1+l^2)/2*c)).neg
    convert h using 1 <;> first | rfl | (unfold loss; ring)
  have hl : Continuous (loss l c) := by unfold loss; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun x _ => d x) (hl.intervalIntegrable a b)
  linarith

/-- The spectral cost has unit rate after half a relaxation time. See `lem:decay`. -/
theorem decay (l c a : ℝ) (hl : 1 ≤ l) (hc : 0 ≤ c) (ha : 1/2 ≤ a) :
    profile l c a ≤ Real.exp (-2*a) * c := by
  have h := Real.sum_le_exp_of_nonneg (sub_nonneg.mpr hl) 3
  norm_num [sum_range_succ, Nat.factorial] at h
  have h₁ : (1+l^2)/2 ≤ Real.exp (l-1) := by linarith
  calc
    _ ≤ Real.exp (l-1) * c * Real.exp (-2*l*a) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hc) (Real.exp_pos _).le
    _ = Real.exp (l-1 + -2*l*a) * c := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hc

end FasterClock
