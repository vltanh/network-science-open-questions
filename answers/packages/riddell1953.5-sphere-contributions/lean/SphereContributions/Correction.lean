module

public import SphereContributions.SeriesDefs

/-! The first correction from the pointwise return-density estimates. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

open Real Filter

private theorem scalar_error {s x y c K p : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hx : x^2 = s) (hy : y^2 = s-1) (hz : 0 < y) (hxy : y ≤ x)
    (hs : 0 < s) (hp : 0 ≤ c - s*x*p) (hb : s*(c-s*x*p) ≤ K) :
    0 ≤ 2*c*(x-y) - (s-1)*p ∧
    2*c*(x-y) - (s-1)*p ≤ 2*(2*c+K)/y - 2*(2*c+K)/x := by
  have hxp := hz.trans_le hxy
  have ht : (x+y)*(x-y) = 1 := by nlinarith
  have hbnd : s*(x-y)^2 ≤ 1 := by
    have hb' : x*(x-y) ≤ 1 := by nlinarith
    have hl : 0 ≤ x*(x-y) := mul_nonneg hxp.le (sub_nonneg.mpr hxy)
    calc
      _ = (x*(x-y))^2 := by rw [mul_pow,hx]
      _ ≤ 1 := by nlinarith
  have id : (2*c*(x-y) - (s-1)*p)*(s*x) =
      c*(s*(x-y)^2)+c+(s-1)*(c-s*x*p) := by
    linear_combination c*s * ht
  have high : (2*c*(x-y) - (s-1)*p)*(s*x) ≤ 2*c+K := by
    rw [id]
    nlinarith
  constructor
  · rw [← mul_nonneg_iff_of_pos_right (show 0 < s*x by positivity), id]
    have h : 0 ≤ s-1 := by rw [← hy]; positivity
    positivity
  · rw [← mul_le_mul_iff_left₀ (show 0 < s*x by positivity)]
    apply high.trans
    have bb : y ≤ 2*s*(x-y) := by
      have ht' : y*(x+y) ≤ 2*s := by nlinarith
      have b := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hxy)
      rwa [mul_assoc y, ht, mul_one] at b
    have hh := mul_le_mul_of_nonneg_left bb (show 0 ≤ 2*c+K by positivity)
    field_simp
    linarith

/-- An explicit tail bound for the limiting correction at a collapsed parallel pair. -/
theorem correction_limit (p : ℕ → ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (h : walkEstimate p c K) :
    ∃ D : ℝ, D < 0 ∧ Tendsto (walkCorrection p c) atTop (nhds D) ∧
      ∀ m, 0 ≤ walkCorrection p c m - D ∧
        walkCorrection p c m - D ≤ 2*(2*c+K)/√((m:ℝ)+2) := by
  let f := walkCorrection p c
  let r (m : ℕ) := 2*(2*c+K)/√((m:ℝ)+2)
  have step (m : ℕ) : 0 ≤ f m - f (m+1) ∧ f m - f (m+1) ≤ r m - r (m+1) := by
    have hm := h (m+3) (by omega)
    push_cast at hm
    have hn : ((m:ℝ)+1)+2 = m+3 := by ring
    have hmn : (0:ℝ) < m+2 := by positivity
    have hsn : (0:ℝ) < m+3 := by positivity
    have hv := scalar_error hc hK (sq_sqrt hsn.le)
      (show (√((m:ℝ)+2))^2 = (m:ℝ)+3-1 by rw [sq_sqrt hmn.le]; ring)
      (sqrt_pos.mpr hmn) (sqrt_le_sqrt (by linarith : (m:ℝ)+2 ≤ m+3))
      hsn hm.1 hm.2
    unfold f walkCorrection r
    rw [sum_range_succ]
    push_cast
    rw [hn]
    constructor <;> linarith
  have ha : Antitone f := antitone_nat_of_succ_le fun m => sub_nonneg.mp (step m).1
  have hz : Monotone (fun m => f m - r m) := monotone_nat_of_le_succ fun m => by
    linarith [(step m).2]
  have lower (j m : ℕ) : f j - r j ≤ f m := by
    have hr (k : ℕ) : 0 ≤ r k := by unfold r; positivity
    rcases le_total j m with hj | hj
    · exact (hz hj).trans (sub_le_self _ (hr _))
    · exact (sub_le_self _ (hr _)).trans (ha hj)
  have hbd : BddBelow (Set.range f) := ⟨f 0 - r 0, fun y ⟨m,hm⟩ => hm ▸ lower _ m⟩
  have h₀ : f 0 < 0 := by
    simp only [f, walkCorrection, sum_range_zero, zero_sub]
    exact neg_lt_zero.mpr (by positivity)
  refine ⟨⨅ n, f n, lt_of_le_of_lt (ciInf_le hbd 0) h₀, tendsto_atTop_ciInf ha hbd,
    fun m => ⟨sub_nonneg.mpr (ciInf_le hbd m),?_⟩⟩
  have t : f m - r m ≤ ⨅ n, f n := le_ciInf (lower m)
  change f m - _ ≤ r m
  linarith

end

end SphereContributions
