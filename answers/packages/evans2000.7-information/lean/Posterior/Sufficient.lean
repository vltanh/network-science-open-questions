module

public import Posterior.Products

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Posterior

variable {V : Type}

private theorem paired (a b c d e f g h : ℝ) (ha : 0 < a) (he : 0 < e)
    (h₁ : a * d = b * c) (h₂ : e * h = f * g)
    (hc : 0 ≤ (b * e - f * a) * (c * e - g * a)) :
    b * g + f * c ≤ a * h + e * d := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha he)).mp
  linarith [congrArg (· * e ^ 2) h₁, congrArg (· * a ^ 2) h₂]

/-- Infer submodular log posteriors from aligned multiplicative factors. See `thm:factors`. -/
theorem factorCriterion {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p : X → Y → ℝ) (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y)
    (w : X → Y → ℝ) (hw : ∀ x y, 0 < w x y)
    (hr : ∀ x y, a x * p x y / output a p y = w x y / ∑ j, w j y)
    (hm : ∀ x y z, w x (y ⊓ z) * w x (y ⊔ z) = w x y * w x z)
    (hc : ∀ x j y z,
      0 ≤ (w x y * w j (y ⊓ z) - w j y * w x (y ⊓ z)) *
          (w x z * w j (y ⊓ z) - w j z * w x (y ⊓ z))) :
    ∀ x, submodular (score a p x) := by
  let U (y : Y) := ∑ j, w j y
  have hU (y : Y) : 0 < U y := sum_pos (fun j _ ↦ hw j y) univ_nonempty
  have he (x : X) (y : Y) : score a p x y = Real.log (w x y) - Real.log (U y) - Real.log (a x) := by
    have h := congrArg Real.log (hr x y)
    rw [Real.log_div (mul_pos (ha x) (hp x y)).ne' (output_pos ha hp y).ne',
      Real.log_mul (ha x).ne' (hp x y).ne', Real.log_div (hw x y).ne' (hU y).ne'] at h
    unfold score
    unfold U
    linarith
  intro x y z
  let l := y ⊓ z
  let u := y ⊔ z
  have hpair (i j : X) :
      w i y * w j z + w j y * w i z ≤ w i l * w j u + w j l * w i u :=
    paired _ _ _ _ _ _ _ _ (hw i l) (hw j l) (hm i y z) (hm j y z) (hc i j y z)
  have hsum := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hpair i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  have hu : U y * U z ≤ U l * U u := by
    unfold U
    linarith
  have hlog := Real.log_le_log (mul_pos (hU y) (hU z)) hu
  rw [Real.log_mul (hU y).ne' (hU z).ne', Real.log_mul (hU l).ne' (hU u).ne'] at hlog
  have hmod := congrArg Real.log (hm x y z)
  rw [Real.log_mul (hw x l).ne' (hw x u).ne', Real.log_mul (hw x y).ne' (hw x z).ne'] at hmod
  simp_rw [he]
  unfold l u at *
  linarith

end Posterior
