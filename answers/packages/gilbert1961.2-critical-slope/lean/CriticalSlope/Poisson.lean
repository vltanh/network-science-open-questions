module

public import CriticalSlope.Arms
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Real

namespace CriticalSlope


/-- The conditional event probability averaged over a Poisson count. -/
noncomputable def law (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑' k, t^k / k.factorial * p k

def diff (p : ℕ → ℝ) (k : ℕ) := p (k+1) - p k

variable {p : ℕ → ℝ}

theorem kernel_summable (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    Summable (fun k : ℕ => x^k / k.factorial * p k) := by
  apply (Real.summable_pow_div_factorial |x|).of_norm_bounded
  intro i
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (hp i).1,
    Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (hp i).2

theorem kernel_deriv (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' k, t^k / k.factorial * p k)
      (∑' k, x^k / k.factorial * p (k+1)) x := by
  let g := fun (k : ℕ) (t : ℝ) => t^(k+1) / (k+1).factorial * p (k+1)
  let g' := fun (k : ℕ) (t : ℝ) => t^k / k.factorial * p (k+1)
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (g k) (g' k t) t := by
    have a := (((hasDerivAt_id' t).pow (k+1)).div_const ((k+1).factorial:ℝ)).mul_const
      (p (k+1))
    convert a using 1
    simp only [g', Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel,
      mul_one]
    field_simp
  let R := |x|+1
  let W := Set.Ioo (-R) R
  have hx : x ∈ W := by
    change -(|x|+1) < x ∧ x < |x|+1
    constructor <;> linarith [le_abs_self x, neg_le_abs x]
  have major (k : ℕ) (t : ℝ) (h : t ∈ W) : ‖g' k t‖ ≤ R ^ k / k.factorial := by
    have a : |t| ≤ R := (abs_lt.mpr h).le
    simp only [g',Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (hp (k+1)).1,
      Nat.abs_cast]
    refine (mul_le_of_le_one_right (by positivity) (hp (k+1)).2).trans ?_
    gcongr
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun k t _ => hd k t) major hx ((kernel_summable hp x).comp_injective Nat.succ_injective) hx
  refine (h.const_add (p 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [(kernel_summable hp t).tsum_eq_zero_add]
  simp [g]

theorem law_deriv (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (law p) (law (diff p) x) x := by
  have a := ((hasDerivAt_id' x).neg.exp).mul (kernel_deriv hp x)
  have hs : Summable (fun k : ℕ => x^k / k.factorial * p (k+1)) :=
    kernel_summable (fun k => hp (k+1)) x
  convert a using 1
  · rfl
  unfold law diff
  simp only [Pi.neg_apply]
  simp_rw [mul_sub, hs.tsum_sub (kernel_summable hp x)]
  ring

theorem law_zero (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) : law p 0 = p 0 := by
  unfold law
  rw [(kernel_summable hp 0).tsum_eq_zero_add]
  simp

theorem law_nonneg (hp : ∀ i, 0 ≤ p i) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ law p x := by
  unfold law
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => ?_)
  exact mul_nonneg (by positivity) (hp k)

theorem law_le {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t)
    (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) :
    law p x ≤ Real.exp t * law p t := by
  have h := (kernel_summable hp x).tsum_le_tsum (show ∀ k : ℕ,
      x^k / k.factorial * p k ≤ t^k / k.factorial * p k by
    intro k
    exact mul_le_mul_of_nonneg_right (by gcongr) (hp k).1)
    (kernel_summable hp t)
  have pos : 0 ≤ ∑' k : ℕ, x^k / k.factorial * p k :=
    tsum_nonneg fun k => mul_nonneg (by positivity) (hp k).1
  unfold law
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (mul_le_of_le_one_left pos (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans h

/-- For an increasing event, the probability gained by filling a cell
is controlled by the probability gained by a single extra point. -/
theorem cell_bound (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (mon : Monotone p)
    {t : ℝ} (ht : 0 < t) :
    law p t - p 0 ≤ t * Real.exp t * law (diff p) t := by
  have cont : Continuous (law p) := continuous_iff_continuousAt.mpr fun x =>
    (law_deriv hp x).continuousAt
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope (law p) (law (diff p)) ht
    cont.continuousOn (fun x _ => law_deriv hp x)
  have pd (k : ℕ) : diff p k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (mon (Nat.le_succ k)), sub_le_self _ (hp k).1 |>.trans (hp (k+1)).2⟩
  have h := law_le hx.1.le hx.2.le pd
  rw [eq, sub_zero, law_zero hp] at h
  exact ((div_le_iff₀ ht).mp h).trans_eq (by ring)

end CriticalSlope
