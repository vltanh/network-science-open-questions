module

public import TreeCounts.Spectrum

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ}

open scoped MatrixOrder

lemma det_compare (ha : A.PosDef) (hb : B.PosSemidef)
    (h : 0 < (A⁻¹ * (A-B)).trace) : B.det < A.det := by
  let R := CFC.sqrt A⁻¹
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self _ ha.inv.posSemidef.nonneg
  have hp := hb.mul_mul_conjTranspose_same R
  rw [hr.isHermitian.eq] at hp
  have ht : (R * B * R).trace < Fintype.card V := by
    rw [trace_mul_cycle, he]
    rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      trace_sub,trace_one] at h
    exact sub_pos.mp h
  have hd := det_lt_one hp ht
  have hi : (R * R).det * A.det = 1 := by
    rw [he, ← det_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      det_one]
  rw [det_mul] at hi
  rw [det_mul,det_mul] at hd
  have hm := mul_lt_mul_of_pos_right hd ha.det_pos
  nlinarith only [hm,congrArg (fun t => t * B.det) hi]

noncomputable def sizeSq (x : V → ℝ) := ∑ i, x i ^ 2

omit [DecidableEq V] in
lemma mul_size (C : Matrix V V ℝ) (x : V → ℝ) :
    sizeSq (C *ᵥ x) ≤ energy C * sizeSq x := by
  unfold energy sizeSq
  rw [sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (C i) x

lemma inverse_size (hc : C.IsHermitian) (h : energy C ≤ 1/9) (x : V → ℝ) :
    sizeSq ((1-C)⁻¹ *ᵥ x) ≤ (9/4) * sizeSq x := by
  let y := (1-C)⁻¹ *ᵥ x
  have hp := (pos_of_energy hc (by linarith)).det_pos
  have he : (1-C) *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.ne'),one_mulVec]
  have ht : 2 * sizeSq y - 6 * sizeSq (C *ᵥ y) ≤ 3 * sizeSq x := by
    rw [sub_mulVec,one_mulVec] at he
    conv_rhs => rw [← he]
    simp only [sizeSq,mul_sum,← sum_sub_distrib,Pi.sub_apply]
    exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (y i - 3 * (C *ᵥ y) i)]
  have hn : 0 ≤ sizeSq y := sum_nonneg fun _ _ => sq_nonneg _
  change sizeSq y ≤ _
  nlinarith only [ht, mul_size C y, mul_le_mul_of_nonneg_right h hn]

noncomputable def rowLength (A : Matrix V V ℝ) (i : V) := Real.sqrt (sizeSq (A i))

omit [DecidableEq V] in
lemma row_sq (A : Matrix V V ℝ) (i : V) :
    rowLength A i ^ 2 = sizeSq (A i) :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma remainder_entry (hc : C.IsHermitian) (h : energy C ≤ 1/9) (i j : V) :
    |(C * (1-C)⁻¹ * C) i j| ≤ 3/2 * rowLength C i * rowLength C j := by
  let v := (1-C)⁻¹ *ᵥ C j
  have he : (C * (1-C)⁻¹ * C) i j = ∑ a, C i a * v a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => congrArg (C i a * ·) ?_
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [show C b j = C j b from hc.apply j b]
  rw [he]
  have hv : sizeSq v ≤ 9/4 * sizeSq (C j) := inverse_size hc h _
  have hn : 0 ≤ sizeSq (C i) := sum_nonneg fun _ _ => sq_nonneg _
  have hu := (sum_mul_sq_le_sq_mul_sq univ (C i) v).trans
    (mul_le_mul_of_nonneg_left hv hn)
  have hi : 0 ≤ rowLength C i := Real.sqrt_nonneg _
  have hj : 0 ≤ rowLength C j := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,row_sq,row_sq]
  unfold sizeSq at hu ⊢
  linarith only [hu]

lemma expand_inverse (ha : A.PosDef) :
    A⁻¹ = 1 + (1-A) + (1-A) * A⁻¹ * (1-A) := by
  have hu := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  rw [sub_mul,one_mul,Matrix.mul_nonsing_inv _ hu,mul_sub,mul_one,
    sub_mul,one_mul,Matrix.nonsing_inv_mul _ hu]
  abel

theorem inverse_entry (hc : C.IsHermitian) (h : energy C ≤ 1/9) {i j : V} (hij : i ≠ j) :
    |(1-C)⁻¹ i j - C i j| ≤ 3/2 * rowLength C i * rowLength C j := by
  have he := expand_inverse (pos_of_energy hc (by linarith))
  rw [sub_sub_cancel] at he
  rw [he,Matrix.add_apply,Matrix.add_apply,Matrix.one_apply_ne hij,zero_add,add_sub_cancel_left]
  exact remainder_entry hc h i j

end TreeCounts
