module

public import Renewal.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Renewal

variable {V : Type}

/-- Extract a positive probability from a positive mean density. See `lem:density`. -/
theorem density {I : Type} [Fintype I] (w f : I → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : ∀ i, f i ≤ 1) (he : 2*a ≤ ∑ i, w i * f i) :
    a ≤ ∑ i ∈ univ.filter (fun i => a ≤ f i), w i := by
  by_cases ha : 0 ≤ a
  · have h : ∑ i, w i * f i ≤ ∑ i, ((if a ≤ f i then w i else 0) + a * w i) := by
      apply sum_le_sum
      intro i _
      split
      · nlinarith [mul_le_mul_of_nonneg_left (hf i) (hw i), mul_nonneg ha (hw i)]
      · rename_i h
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw i)
    rw [sum_add_distrib, ← mul_sum, hn] at h
    rw [sum_filter]
    linarith
  · exact (le_of_not_ge ha).trans (sum_nonneg fun i _ => hw i)

/-- Product tail from independent directional moments. See `lem:averaged`. -/
theorem averaged {I : Type} [Fintype I] (w u v : I → ℝ) (N s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hn : 0 ≤ N) (hs : 0 ≤ s)
    (hi : ∑ i, w i * (u i ^ s * v i ^ s) =
      (∑ i, w i * u i ^ s) * (∑ i, w i * v i ^ s)) :
    (∑ i ∈ univ.filter (fun i => N ≤ u i * v i), w i) * N ^ s ≤
      (∑ i, w i * u i ^ s) * (∑ i, w i * v i ^ s) := by
  rw [← hi, sum_mul]
  refine le_trans (b := ∑ i ∈ univ.filter (fun i => N ≤ u i * v i),
      w i * (u i ^ s * v i ^ s)) ?_ ?_
  · apply sum_le_sum
    intro i hi'
    rw [← Real.mul_rpow (hu i) (hv i)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn (mem_filter.mp hi').2 hs) (hw i)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    exact fun i _ _ => mul_nonneg (hw i)
      (mul_nonneg (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (hv i) _))

/-- Charge short cycles to the following long wall. See `lem:walls`. -/
theorem walls {I : Type} (S : Finset I) (d w : I → ℝ) (M E D : ℝ)
    (hm : 0 ≤ M) (hw : ∀ i ∈ S, 1 ≤ w i)
    (hd : ∀ i ∈ S, d i ≤ 2 * w i + M)
    (ht : D ≤ E + ∑ i ∈ S, d i) :
    D - E ≤ (2 + M) * ∑ i ∈ S, w i := by
  apply (sub_le_iff_le_add'.mpr ht).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  nlinarith [hd i hi, hw i hi]

/-- Combine independent strip costs. See `lem:crossing`. -/
theorem crossing {I : Type} (S : Finset I) (p w : I → ℝ) (c m : ℝ)
    (hc : 0 ≤ c) (hm : m ≤ ∑ i ∈ S, w i) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hb : ∀ i ∈ S, p i ≤ Real.exp (-(c * w i))) :
    ∏ i ∈ S, p i ≤ Real.exp (-(c * m)) := by
  apply (prod_le_prod₀ hp hb).trans
  rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hc))

end Renewal
