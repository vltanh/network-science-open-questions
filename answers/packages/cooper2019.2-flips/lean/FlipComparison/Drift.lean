module

public import FlipComparison.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FlipComparison

/-- Edge weighting on a Laplacian eigenmode, `lem:weighted`. -/
theorem weighted {I : Type} [Fintype I] (D E U : I → ℝ) (s d t a : ℝ)
    (_hd : 0 < d) (ht : 0 < t) (hs : t ≤ |s|) (ha : 0 ≤ a)
    (hb : 2*a ≤ t) (hc : 64*a*d ≤ t^2)
    (hD : ∀ i, 0 ≤ D i) (hE : ∀ i, 0 ≤ E i) (hU : ∀ i, 0 ≤ U i)
    (h : ∀ i, (s-D i)^2 * E i ≤ 2*D i*U i)
    (hu : ∑ i, U i = 2*d * ∑ i, E i) :
    3*a * (∑ i, E i) ≤ 4 * ∑ i, D i * E i := by
  have ht2 : 0 < t^2 := by positivity
  have hi (i : I) : t^2 * (a*E i) ≤ t^2 * (D i*E i) + 8*a^2*U i := by
    have he := hE i
    have hw := hU i
    have hz := hD i
    by_cases h₁ : a ≤ D i
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ he) ht2.le)
        (by positivity)
    have h₂ : t^2 ≤ 4*(s-D i)^2 := by
      rcases le_abs.mp hs with h' | h'
      · nlinarith [mul_nonneg (show 0 ≤ 2*(s-D i)-t by linarith)
                     (show 0 ≤ 2*(s-D i)+t by linarith)]
      · nlinarith [mul_nonneg (show 0 ≤ t-2*(s-D i) by linarith)
                     (show 0 ≤ -2*(s-D i)-t by linarith)]
    have h₃ : t^2 * E i ≤ 8*a*U i := by
      nlinarith [mul_le_mul_of_nonneg_right h₂ he, h i,
        mul_le_mul_of_nonneg_right (le_of_not_ge h₁) hw]
    nlinarith [mul_le_mul_of_nonneg_left h₃ ha, show 0 ≤ t^2 * (D i*E i) by positivity]
  have H := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hu] at H
  have hp := sum_nonneg (s := univ) (fun i _ => hE i)
  apply le_of_mul_le_mul_left _ ht2
  nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg ha hp)]

/-- Contraction with additive error, `lem:decay`. -/
theorem decay (p : ℕ → ℝ) (g B : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (hb : 0 ≤ B)
    (h : ∀ t, p (t+1) ≤ (1-g)*p t + B) (t : ℕ) :
    p t ≤ (1-g)^t * p 0 + B / g := by
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ t ih =>
    apply (h t).trans
    have hg0 : 0 ≤ 1-g := by linarith
    apply (add_le_add_left (mul_le_mul_of_nonneg_left ih hg0) B).trans
    rw [pow_succ]
    have he : g * (B / g) = B := by field_simp
    linarith

private theorem row {I : Type} [Fintype I] (u r : I → ℝ)
    (hu : ∀ i, |u i| ≤ 1) : correction r u ≤ ∑ i, |r i| := by
  apply sum_le_sum
  intro i _
  calc
    r i * u i ≤ |r i * u i| := le_abs_self _
    _ = |r i| * |u i| := abs_mul _ _
    _ ≤ |r i| * 1 := mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
    _ = _ := mul_one _

/-- Control of the codegree drift, `lem:codegree`. -/
theorem codegree {I : Type} [Fintype I] (u v r s : I → ℝ)
    (a c e t d k b y : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k) (hc : c ≤ d)
    (ha : 0 ≤ a) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hr : ∑ i, |r i| ≤ b) (hs : ∑ i, |s i| ≤ b)
    (hy : y ≤ k * (t - (d-1)*c - d*a) + correction r u + correction s v)
    (ht : t ≤ e) : y ≤ k * (e - d*c + d) + 2*b := by
  have h : t - (d-1)*c - d*a ≤ e - d*c + d := by
    nlinarith [mul_nonneg hd ha]
  linarith [mul_le_mul_of_nonneg_left h hk, row u r hu, row v s hv]

end FlipComparison
