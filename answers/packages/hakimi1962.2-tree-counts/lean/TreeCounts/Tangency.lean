module

public import TreeCounts.Optimal

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

open scoped MatrixOrder

lemma trace_rigidity (h : A.PosSemidef) (hd : 1 ≤ A.det)
    (ht : A.trace ≤ Fintype.card V) : A = 1 := by
  have hp := h.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hd).ne'
  have hf : (∑ i, defect (hp.isHermitian.eigenvalues i)) ≤ 0 := by
    rw [summed_defect hp]
    linarith [Real.log_nonneg hd]
  have hs (i : V) : (hp.isHermitian.eigenvalues i - 1)^2 ≤ 0 := by
    have hi := single_le_sum (f := fun j => defect (hp.isHermitian.eigenvalues j))
      (fun j _ => defect_nonneg (hp.eigenvalues_pos j)) (mem_univ i)
    exact (defect_bounds (hp.eigenvalues_pos i)).1.trans
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
        (le_max_of_le_left zero_le_one)) (hi.trans hf))
  apply sub_eq_zero.mp
  apply energy_zero
  rw [energy_spectral hp.isHermitian]
  exact sum_nonpos fun i _ => hs i

lemma determinant_tangent (ha : A.PosDef) (hb : B.PosSemidef)
    (hd : A.det ≤ B.det) (ht : (A⁻¹ * B).trace ≤ Fintype.card V) :
    B = A := by
  let R := CFC.sqrt A⁻¹
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self _ ha.inv.posSemidef.nonneg
  have hp := hb.mul_mul_conjTranspose_same R
  rw [hr.isHermitian.eq] at hp
  have hu := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  have hi : (R * R).det * A.det = 1 := by
    rw [he,← det_mul,Matrix.nonsing_inv_mul _ hu,det_one]
  have h1 : 1 ≤ (R * B * R).det := by
    have heq : (R * B * R).det = (R * R).det * B.det := by simp only [det_mul]; ring
    rw [heq,← hi]
    exact mul_le_mul_of_nonneg_left hd (he ▸ ha.inv.posSemidef.det_nonneg)
  have h2 : (R * B * R).trace ≤ Fintype.card V := by
    rw [trace_mul_cycle,he]
    exact ht
  have h3 := trace_rigidity hp h1 h2
  have h4 : A⁻¹ * B * A⁻¹ = A⁻¹ :=
    calc
      _ = R * (R * B * R) * R := by simp only [← he,Matrix.mul_assoc]
      _ = A⁻¹ := by rw [h3,mul_one,he]
  have eq := congrArg (fun X => A * X * A) h4
  simp only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul] at eq
  rwa [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one] at eq

lemma strict_midpoint (ha : A.PosDef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (he : B+C = A+A) (h1 : A.det ≤ B.det) (h2 : A.det ≤ C.det) :
    B = A := by
  apply determinant_tangent ha hb h1
  have ht : Fintype.card V ≤ (A⁻¹ * C).trace := by
    by_contra! hn
    apply (det_compare ha hc _).not_ge h2
    rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      trace_sub,trace_one]
    linarith
  have h3 := congrArg (fun X => (A⁻¹ * X).trace) he
  simp only [mul_add, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    trace_add,trace_one] at h3
  linarith

end TreeCounts
