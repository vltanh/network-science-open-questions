module

public import StarPaths.Boundary

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarPaths

variable {V : Type}

/-- Products of successive conditional estimates with additive losses. See `lem:iteration`. -/
theorem iteration (Z e r : ℕ → ℝ) (n : ℕ) (hz : 0 ≤ Z 0)
    (he : ∀ i < n, 0 ≤ e i ∧ e i ≤ 1) (hr : ∀ i < n, 0 ≤ r i)
    (h : ∀ i < n, (1-e i)*Z i - r i ≤ Z (i+1)) :
    (1-∑ i ∈ range n, e i)*Z 0 - ∑ i ∈ range n, r i ≤ Z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i h' => he i (by omega)) (fun i h' => hr i (by omega))
      (fun i h' => h i (by omega))
    have ht := he n (by omega)
    have hs := sum_nonneg (s := range n) (f := e) fun i h' =>
      (he i (by simp at h'; omega)).1
    have hu := sum_nonneg (s := range n) (f := r) fun i h' =>
      hr i (by simp at h'; omega)
    rw [sum_range_succ, sum_range_succ]
    refine le_trans ?_ (h n (by omega))
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hi
      (sub_nonneg.mpr ht.2)) (le_refl (r n)))
    nlinarith [mul_nonneg ht.1 (mul_nonneg hs hz), mul_nonneg ht.1 hu]

/-- Poisson convolution of preformed and matching cycles. See `lem:closure`. -/
theorem closure (c : ℕ) (j b₁ γ : ℝ) :
    ∑ r ∈ range (c+1), (2*j*γ)^r * b₁^(c-r) * (c.choose r : ℝ) =
      (b₁+2*j*γ)^c := by
  rw [← add_pow, add_comm]

end StarPaths
