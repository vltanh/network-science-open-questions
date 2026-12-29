module

public import HyperbolicIsing.Shadows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HyperbolicIsing

variable {V : Type}

/-- Estimate a bilinear form from separate row and column sums. See `lem:schur`. -/
theorem schur {I : Type} [Fintype I] (H : I → I → ℝ) (f g : I → ℝ)
    (R C : ℝ) (hp : ∀ i j, 0 ≤ H i j) (hR : ∀ i, ∑ j, H i j ≤ R)
    (hC : ∀ j, ∑ i, H i j ≤ C) :
    (∑ i, ∑ j, H i j * f i * g j)^2 ≤ (R * ∑ i, f i ^ 2) * (C * ∑ j, g j ^ 2) := by
  let x (p : I × I) := Real.sqrt (H p.1 p.2) * f p.1
  let y (p : I × I) := Real.sqrt (H p.1 p.2) * g p.2
  have h₁ : (∑ p, x p ^ 2) ≤ R * ∑ i, f i ^ 2 := by
    simp only [x, Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (hp _ _), ← sum_mul]
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)
  have h₂ : (∑ p, y p ^ 2) ≤ C * ∑ j, g j ^ 2 := by
    simp only [y, Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (hp _ _)]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)
  have he : (∑ p, x p * y p) = ∑ i, ∑ j, H i j * f i * g j := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    change Real.sqrt (H i j) * f i * (Real.sqrt (H i j) * g j) = _
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp i j), mul_assoc]
  rw [← he]
  exact (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ ∑ p, x p ^ 2).trans h₁))

/-- Continue a bounded norm through a short interval. See `lem:barrier`. -/
theorem barrier (f : ℝ → ℝ) (d M t : ℝ) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hm : 0 < M) (hs : 4 * d * M * t < 1)
    (hc : ContinuousOn f (Set.Icc 0 t)) (h₀ : f 0 ≤ M)
    (hi : ∀ s ∈ Set.Icc 0 t, f s ≤ M + d * s * (f s)^2) :
    f t < 2 * M := by
  by_contra! hh
  obtain ⟨s, hst, heq⟩ := intermediate_value_Icc ht hc
    (show 2*M ∈ Set.Icc (f 0) (f t) from ⟨by linarith,hh⟩)
  have hg := hi s hst
  rw [heq] at hg
  have h₁ := mul_le_mul_of_nonneg_left hst.2 (show 0 ≤ 4*d*M by positivity)
  linarith only [hg, mul_lt_mul_of_pos_right (h₁.trans_lt hs) hm]

end HyperbolicIsing
