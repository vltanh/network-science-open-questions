module

public import TailCut.Tree

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace TailCut


/-- Expansion of the large layer forces quadratic cut cost. See `thm:expansion`. -/
theorem expansion (q p m C B G e δ : ℝ) (hq : 100000 ≤ q) (hp : p = (10*q)^4)
    (hδ : 0 < δ) (hm : 0 ≤ m) (hC : m ≤ C) (hex : C ≥ δ*q*m*(1-m/p))
    (hb : 1/(2*q) ≤ B) (hu : B ≤ 1/(q+3/4)) (hg : p/5 ≤ G)
    (h : Bool) (j : ℝ) (hj : j ≤ q)
    (bal : h = false → q+1 ≤ m+j)
    (he : m < q/2 → |e| ≤ 8/q^2)
    (opt : C + G*((if h then 1 else 0) - j*B + e)^2 ≤ q^2) :
    min 1 (δ/4) * q^2 ≤ C := by
  have qp : 0 < q := by linarith
  have pp : 0 < p := hp.symm ▸ (show 0 < (10*q)^4 by positivity)
  have bp : 0 < B := lt_of_lt_of_le (by positivity) hb
  have gp : 0 ≤ G := le_trans (by positivity) hg
  have upper : C ≤ q^2 := le_trans
    (le_add_of_nonneg_right (mul_nonneg gp (sq_nonneg _))) opt
  have half : m ≤ p/2 := by
    rw [hp]
    have x : 1 ≤ q^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right x (sq_nonneg q)]
  have lower : q/2 ≤ m := by
    by_contra! hm'
    have er := abs_le.mp (he hm')
    have err : 8/q^2 ≤ 1/(4*q) := by field_simp; linarith
    have high : 1/(2*q) ≤ 1 - q*(1/(q+3/4)) := by field_simp; linarith
    have twice : 1/(2*q) = 2*(1/(4*q)) := by ring
    have hit : 1/(4*q) ≤ |(if h then (1:ℝ) else 0) - j*B + e| := by
      cases h with
      | true =>
        simp only [↓reduceIte]
        have bound := mul_le_mul hj hu bp.le qp.le
        exact le_trans (by linarith) (le_abs_self _)
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        have bound := mul_le_mul_of_nonneg_right (show 1 ≤ j by linarith [bal rfl]) bp.le
        exact le_trans (by linarith) (neg_le_abs _)
    have sq := pow_le_pow_left₀ (show 0 ≤ 1/(4*q) by positivity) hit 2
    rw [sq_abs] at sq
    have h0 := mul_le_mul hg sq (sq_nonneg _) gp
    have h1 : p/5*(1/(4*q))^2 = 125*q^2 := by
      rw [hp]
      field_simp
      ring
    nlinarith only [h1,h0,opt,hC,hm,sq_pos_of_pos qp]
  have rest : 1/2 ≤ 1-m/p := by
    have mm : m/p ≤ 1/2 := (div_le_iff₀ pp).mpr (by linarith)
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right 1 (δ/4)) (sq_nonneg q)) ?_
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left lower (mul_pos hδ qp).le)
    rest (by norm_num) (by positivity)
  linarith only [hh,hex]

end TailCut
