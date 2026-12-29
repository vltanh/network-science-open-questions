module

public import WideFlow.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WideFlow



/-- The mark bound on a connected set implies a positive cut margin. See `lem:deficit`. -/
theorem deficit (d s e t : ℤ) (he : 10*e ≤ 11*s) (hd : 4 ≤ d)
    (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2 - 1)*s) :
    2*(d*s-2*e-2*t) ≥ s := by
  have hround : ((d+1)/2 - 1) ≤ d-3 := by omega
  have h := mul_le_mul_of_nonneg_right hround hs
  linarith

/-- Separated marks give a positive cut margin in degree three. See `lem:cubic`. -/
theorem cubic (s e t : ℤ) (he : 10*e ≤ 11*s)
    (hs : 0 ≤ s) (ht : 3*t ≤ s) :
    10*(3*s-2*e-2*t) ≥ s := by
  linarith

/-- A lower bound on unique planted mass controls width conditioning. See `lem:transfer`. -/
theorem transfer (allPlant goodPlant badPlant total bad : ℝ)
    (hp : 0 < allPlant) (hg : 0 < goodPlant) (hb : 0 ≤ bad)
    (ht : goodPlant ≤ total) (hi : bad ≤ badPlant) :
    bad / total ≤ (badPlant / allPlant) / (goodPlant / allPlant) := by
  have ht' : 0 < total := hg.trans_le ht
  rw [div_div_div_cancel_right₀ hp.ne', div_le_div_iff₀ ht' hg]
  exact mul_le_mul hi ht hg.le (hb.trans hi)

/-- Counting endpoints in pairs still saves half the required marks. See `lem:crossed`. -/
theorem crossed (s u t : ℤ) (ht : s ≤ 4*t) :
    s ≤ 8*(max t (2*u) - u) := by
  omega

/-- The total distance moved is bounded by the drop in cut value. See `lem:motion`. -/
theorem motion (c m : ℕ → ℤ) (k : ℕ)
    (h : ∀ i, 4*c (i+1) + m i ≤ 4*c i) :
    4*c k + ∑ i ∈ range k, m i ≤ 4*c 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linarith [h k]

end WideFlow
