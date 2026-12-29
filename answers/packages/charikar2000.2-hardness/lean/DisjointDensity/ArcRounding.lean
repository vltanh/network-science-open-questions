module

public import DisjointDensity.Hyperplane

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

private theorem min_shift (a b d : ℝ) (hd : 0 ≤ d) :
    min a (b+d) ≤ min a b + d := by
  rw [← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hd) le_rfl

/-- An individual normalized level in the semidefinite rounding rule. See `lem:oneLevel`. -/
theorem oneLevel (c R z r t ρ : ℝ) (hc : 0 < c) (hR : 1 ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 ≤ r) (hm : r ≤ min (R/c) c)
    (ht : 0 ≤ t) (ht' : c*t ≤ 1) (hρ : ρ ≤ 1)
    (hl : z*r/R - min (r/R) (t*(1-z/R)) - c*(1-z) ≤ (c+1/c)*ρ) :
    z * (1/2 + (r/R - min (r/R) (t*(1-1/R))) / (c+1/c) / Real.pi) ≤ hemisphere ρ := by
  have hR' : 0 < R := by linarith
  have hk : 0 < c+1/c := by positivity
  have h₁ : r/R ≤ c := (div_le_iff₀ hR').mpr
    ((le_min_iff.mp hm).2.trans (by nlinarith))
  have h₂ : r/R ≤ 1/c := by
    rw [div_le_div_iff₀ hR' hc, one_mul]
    exact (le_div_iff₀ hc).mp (le_min_iff.mp hm).1
  have h₃ : t/R ≤ 1/c := by
    rw [div_le_div_iff₀ hR' hc, one_mul, mul_comm]
    exact ht'.trans hR
  let u := min (r/R) (t*(1-1/R))
  have hu : 0 ≤ u := le_min (by positivity)
    (mul_nonneg ht (sub_nonneg.mpr ((div_le_iff₀ hR').mpr (by linarith))))
  have hu' : u ≤ r/R := min_le_left _ _
  have hm' : min (r/R) (t*(1-z/R)) ≤ u + t/R * (1-z) := by
    rw [show t*(1-z/R) = t*(1-1/R) + t/R*(1-z) by ring]
    exact min_shift _ _ _ (mul_nonneg (by positivity) (sub_nonneg.mpr hz'))
  rw [mul_div_assoc] at hl
  apply angle z _ _ hz hz' (div_nonneg (sub_nonneg.mpr hu') hk.le) _ hρ
  · apply le_of_mul_le_mul_left _ hk
    linarith only [hl, min_le_left (r/R) (t*(1-z/R)),
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hz')]
  · apply le_of_mul_le_mul_left _ hk
    rw [mul_sub, mul_div_cancel₀ _ hk.ne']
    linarith only [hl, hm', mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hz'),
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hz'),
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hz')]
  · rw [div_le_iff₀ hk]
    linarith only [hu,h₁,h₂]


private theorem level_penalty (R ν l r : ℝ) (hR : 0 < R) (hr : 0 ≤ r) :
    min (r/R) ((if r ≤ l then ν*r else 0)*(1-1/R)) =
      min 1 (ν*(R-1)) * (if r ≤ l then r else 0) / R := by
  split
  · rw [mul_div_assoc, min_mul_of_nonneg _ _ (div_nonneg hr hR.le), one_mul]
    congr 1
    field_simp
  · simp [min_eq_right (div_nonneg hr hR.le)]

private theorem loss_bound (R ν m l c : ℝ) (hR : 1 ≤ R)
    (hc : 0 < c) (hl : 0 ≤ l) (hl' : l ≤ m) (hcl : c*ν*l ≤ 1) :
    m * max 0 (m - (R-1)/c) ≤ m^2 - min 1 (ν*(R-1)) * l^2 := by
  have hm := hl.trans hl'
  rw [mul_max_of_nonneg _ _ hm, max_le_iff, mul_zero]
  refine ⟨by linarith only [pow_le_pow_left₀ hl hl' 2,
    mul_le_mul_of_nonneg_right (min_le_left 1 (ν*(R-1))) (sq_nonneg l)], ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ν*(R-1))) (sq_nonneg l)
  have h₂ : ν * l^2 ≤ m / c := by
    rw [le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_right hcl hl, hl']
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hR)
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₁,h₃]

private theorem score_bound (c R m L : ℝ) (hc : 0 < c) (hR : 1 ≤ R)
    (hm : m = min (R/c) c)
    (hL : m * max 0 (m - (R-1)/c) ≤ m^2 - L) :
    scoreCurve c R ≤ m/2 + (m^2 - L)/(2*R*(c+1/c)*Real.pi) := by
  have hp : 0 < R := by linarith
  have hm' : 0 ≤ m := by rw [hm]; positivity
  rw [curve c R hc hR]
  rw [← hm]
  apply add_le_add_right
  have hπ : Real.pi ≤ 22/7 := by linarith [Real.pi_lt_d4]
  have hk : 0 < c+1/c := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul_of_nonneg_left hπ
    (show 0 ≤ 14*m * max 0 (m - (R-1)/c)*R*(c+1/c) by positivity)
  linarith only [ht, mul_le_mul_of_nonneg_right hL (show 0 ≤ R*(c+1/c) by positivity)]


/-- Midpoint quadrature for one arc, with its eligibility and conflict thresholds.
See `thm:arcScore`. -/
theorem arcScore (I : Type) [Fintype I] (c R z ν l : ℝ)
    (hc : 0 < c) (hR : 1 ≤ R) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hν : 0 ≤ ν) (hl : 0 ≤ l) (hl' : l ≤ min (R/c) c) (hcl : c*ν*l ≤ 1)
    (r w ρ : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ i, r i ≤ min (R/c) c) (hρ : ∀ i, ρ i ≤ 1)
    (hcor : ∀ i, z*r i/R - min (r i/R) ((if r i ≤ l then ν*r i else 0) * (1-z/R)) -
      c*(1-z) ≤ (c+1/c)*ρ i)
    (hmass : ∑ i, w i = min (R/c) c)
    (hfirst : ∑ i, w i*r i = (min (R/c) c)^2/2)
    (hpart : ∑ i, w i * (if r i ≤ l then r i else 0) = l^2/2) :
    z * scoreCurve c R ≤ ∑ i, w i * hemisphere (ρ i) := by
  let m := min (R/c) c
  let a := min 1 (ν*(R-1))
  let t (i : I) := if r i ≤ l then ν*r i else 0
  let y (i : I) := if r i ≤ l then r i else 0
  have hp : 0 < R := by linarith
  have h : scoreCurve c R ≤ m/2 + (m^2 - a*l^2)/(2*R*(c+1/c)*Real.pi) :=
    score_bound c R m _ hc hR rfl (loss_bound R ν m l c hR hc hl hl' hcl)
  apply (mul_le_mul_of_nonneg_left h hz).trans
  let L (i : I) := z * (1/2 + (r i/R - a * y i / R) / (c+1/c) / Real.pi)
  have point (i : I) : L i ≤ hemisphere (ρ i) := by
    have ht : 0 ≤ t i := by
      unfold t
      split
      · exact mul_nonneg hν (hr i)
      · exact le_rfl
    have ht' : c * t i ≤ 1 := by
      unfold t
      split
      · next hle =>
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hcl
      · norm_num
    have hi := oneLevel c R z (r i) (t i) (ρ i) hc hR hz hz' (hr i) (hm i) ht ht'
      (hρ i) (hcor i)
    unfold t at hi
    rw [level_penalty _ _ _ _ hp (hr i)] at hi
    exact hi
  have he : ∑ i, w i * L i = z * (m/2 + (m^2 - a*l^2)/(2*R*(c+1/c)*Real.pi)) := by
    calc
      _ = ∑ i, (z/2 * w i + (z/(R*(c+1/c)*Real.pi)) * (w i*r i) -
          (z*a/(R*(c+1/c)*Real.pi)) * (w i*y i)) := by
        apply sum_congr rfl
        intro i _
        unfold L
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hmass, hfirst]
        change ∑ i, w i*y i = l^2/2 at hpart
        rw [hpart]
        unfold m
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  rw [← he]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)

end DisjointDensity
