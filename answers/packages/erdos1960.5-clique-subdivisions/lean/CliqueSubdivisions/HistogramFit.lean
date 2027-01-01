module

public import CliqueSubdivisions.HistogramRates

@[expose] public section

namespace CliqueSubdivisions.Histogram

open Finset
open scoped BigOperators Classical

noncomputable section

variable {s n R u : ℕ} {α z ζ δ : ℝ}

private lemma rate_linear (hz : 0 < z) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) (t : Fin R → ℝ) (ht : ∀ i, |t i| ≤ (i.val:ℝ)+2) :
    |∑ i, t i * (tiltRates R α z i - exactRates R n ζ i)| ≤ 64 * n * ζ^4 * δ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (geometric_sum (C := 32*n*ζ^4*δ) (by positivity) ?_).trans_eq (by ring)
  intro i
  rw [abs_mul]
  have ht' := (ht i).trans (linear_bound i.val)
  have h := rate_error R hz hζ hδ hδ' hbase htilt i
  have hb := exact_bound n hζ i
  refine (mul_le_mul ht' (h.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (abs_nonneg _) (by positivity)).trans ?_
  have he := pow_le_pow_left₀ (show 0 ≤ 8*ζ by positivity)
    (show 8*ζ ≤ 1/2 by linarith only [hζ']) i.val
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
  rw [pow_add, mul_pow, show (8:ℝ) = 2*4 by norm_num, mul_pow]
  ring

private lemma coeff_le_one (k : ℕ) : coeff k ≤ 1 := by
  rw [coeff, div_le_iff₀ (by positivity : (0:ℝ) < (k+2).factorial), one_mul]
  exact_mod_cast show 2 ≤ (k+2).factorial from
    (show 2 ≤ (2:ℕ).factorial by norm_num).trans (Nat.factorial_le (by omega))

private lemma tilt_variance (hα : 0 < α) (hz : 0 < z) (hz' : z ≤ 1/16)
    (t : Fin R → ℝ) (ht : ∀ i, |t i| ≤ (i.val:ℝ)+2) :
    (∑ i, t i^2 * tiltRates R α z i) ≤ 8 * α * z^2 := by
  refine (geometric_sum (C := 4*α*z^2) (by positivity) ?_).trans_eq (by ring)
  intro i
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ((ht i).trans (linear_bound i.val)) 2
  rw [sq_abs] at ht'
  have he : tiltRates R α z i ≤ α*z^(i.val+2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le (coeff_le_one _)) (by positivity)
  refine (mul_le_mul ht' he (tilt_nonneg R hα hz i) (by positivity)).trans ?_
  have hx := pow_le_pow_left₀ (show 0 ≤ 4*z by positivity)
    (show 4*z ≤ 1/2 by linarith only [hz']) i.val
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [pow_add, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm i.val, pow_mul]
  ring

private lemma shift_bound (hα : 0 < α) (hz : 0 < z) (hz' : z ≤ 1/16)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ) (t : Fin R → ℝ) (ht : ∀ i, |t i| ≤ (i.val:ℝ)+2)
    {d l : ℝ} (hl : 0 < l) (hfit : d + ∑ i, t i * exactRates R n ζ i = l) :
    shiftCost (tiltRates R α z) t d l ≤ ((64*n*ζ^4*δ)^2 + 8*α*z^2 + 1) / l := by
  have h := rate_linear hz hζ hζ' hδ hδ' hbase htilt t ht
  have he : d + (∑ i, t i * tiltRates R α z i) - l =
      ∑ i, t i * (tiltRates R α z i - exactRates R n ζ i) := by
    simp only [mul_sub, sum_sub_distrib]
    linarith only [hfit]
  unfold shiftCost
  rw [he]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₂
  exact div_le_div_of_nonneg_right (add_le_add_left
    (add_le_add h₂ (tilt_variance hα hz hz' t ht)) 1) hl.le

lemma tilt_cost_bound (hα : 0 < α) (hz : 0 < z) (hz' : z ≤ 1/16)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/32) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hbase : |α - n * poissonAtom ζ 2| ≤ δ * (n * poissonAtom ζ 2))
    (htilt : |z - ζ| ≤ δ * ζ)
    (h₀ : (s:ℝ)-u + (∑ i, ((i.val:ℝ)+1)*exactRates R n ζ i) = α)
    (h₁ : (u:ℝ) - (∑ i, ((i.val:ℝ)+2)*exactRates R n ζ i) = α*z/3) :
    tiltCost s R u α z ≤ ((64*n*ζ^4*δ)^2 + 1) * (4/(α*z)) + 32*z := by
  have h := shift_bound (R := R) hα hz hz' hζ hζ' hδ hδ' hbase htilt
  have ha := h (fun i : Fin R => (i.val:ℝ)+1)
    (fun i => by rw [abs_of_nonneg (by positivity)]; linarith) hα h₀
  have hb := h (fun i : Fin R => -((i.val:ℝ)+2))
    (fun i => by rw [abs_neg, abs_of_nonneg (by positivity)])
    (show 0 < α*z/3 by positivity)
    (show (u:ℝ) + _ = _ by simpa only [neg_mul, sum_neg_distrib, sub_eq_add_neg] using h₁)
  let C := (64*n*ζ^4*δ)^2 + 8*α*z^2 + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hpart : C/α + C/(α*z/3) ≤ C * (4/(α*z)) := by
    rw [div_eq_mul_one_div C, div_eq_mul_one_div C, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc
    field_simp
    linarith only [hz']
  refine (add_le_add ha hb).trans (hpart.trans_eq ?_)
  unfold C
  field_simp
  ring

end

end CliqueSubdivisions.Histogram
