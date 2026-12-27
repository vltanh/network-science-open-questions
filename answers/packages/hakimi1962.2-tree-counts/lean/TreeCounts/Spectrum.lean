module

public import TreeCounts.Bounds
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ}

/-- Squared Frobenius norm. -/
noncomputable def energy (C : Matrix V V ℝ) := ∑ i, ∑ j, (C i j)^2

omit [DecidableEq V] in
lemma energy_trace (hc : C.IsHermitian) : energy C = (C * C).trace := by
  simp only [energy, trace, diag_apply, Matrix.mul_apply, sq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [show C j i = C i j from hc.apply i j]

lemma energy_spectral (h : A.IsHermitian) :
    energy (A - 1) = ∑ i, (h.eigenvalues i - 1)^2 := by
  rw [energy_trace (h.sub isHermitian_one)]
  conv_lhs => rw [h.spectral_theorem]
  let f := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) h.eigenvectorUnitary
  have hm : (1 : Matrix V V ℝ) = f 1 := (map_one f).symm
  change ((f _ - 1) * (f _ - 1)).trace = _
  rw [hm, ← map_sub, ← map_mul]
  unfold f
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,h.eigenvectorUnitary.property.1,one_mul]
  rw [← Matrix.diagonal_one, diagonal_sub, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

lemma energy_spectral' (h : (1-C).IsHermitian) :
    energy C = ∑ i, (h.eigenvalues i - 1)^2 := by
  simpa [energy] using energy_spectral h

lemma summed_defect (h : A.PosDef) :
    ∑ i, defect (h.isHermitian.eigenvalues i) =
       A.trace - Fintype.card V - Real.log A.det := by
  rw [h.isHermitian.trace_eq_sum_eigenvalues, h.isHermitian.det_eq_prod_eigenvalues]
  simp only [defect, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mul_one,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (h.eigenvalues_pos i).ne')]

lemma logdet_bound (h : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card V := by
  rw [← sub_nonneg, ← summed_defect h]
  exact sum_nonneg fun i _ => defect_nonneg (h.eigenvalues_pos i)

lemma det_lt_one (h : A.PosSemidef) (ht : A.trace < Fintype.card V) :
    A.det < 1 := by
  by_cases h0 : A.det = 0
  · simp [h0]
  have hd := h.posDef_iff_det_ne_zero.mpr h0
  by_contra! he
  linarith [logdet_bound hd, Real.log_nonneg he]

lemma pos_of_energy (hc : C.IsHermitian) (hb : energy C < 1) :
    (1-C).PosDef := by
  have ha := isHermitian_one.sub hc
  rw [ha.posDef_iff_eigenvalues_pos]
  intro i
  rw [energy_spectral' ha] at hb
  have hi := single_le_sum (f := fun j => (ha.eigenvalues j - 1)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg (ha.eigenvalues i)]

lemma deficit_large (hc : (1-C).PosDef) (ht : C.trace = 0)
    (hl : - Real.log (1-C).det < 1/12) :
    energy C ≤ 3 * (- Real.log (1-C).det) := by
  have hd := summed_defect hc
  rw [trace_sub,ht,trace_one] at hd
  simp only [sub_zero,sub_self,zero_sub] at hd
  rw [energy_spectral' hc.isHermitian, ← hd, mul_sum]
  refine sum_le_sum fun i _ => below_threshold (hc.eigenvalues_pos i) ?_
  have hn := single_le_sum (f := fun j => defect (hc.isHermitian.eigenvalues j))
    (fun j _ => defect_nonneg (hc.eigenvalues_pos j)) (mem_univ i)
  exact hn.trans_lt (hd.trans_lt hl)

lemma deficit_small (hc : C.IsHermitian) (ht : C.trace = 0)
    (hb : energy C ≤ 1/16) :
    - Real.log (1-C).det ≤ 2/3 * energy C := by
  have ha := pos_of_energy hc (by linarith)
  have hd := summed_defect ha
  rw [trace_sub,ht,trace_one] at hd
  simp only [sub_zero,sub_self,zero_sub] at hd
  rw [energy_spectral' ha.isHermitian] at hb ⊢
  rw [← hd, mul_sum]
  refine sum_le_sum fun i _ => above_floor ?_
  have hn := single_le_sum (f := fun j => (ha.isHermitian.eigenvalues j - 1)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg (ha.isHermitian.eigenvalues i - 3/4)]

theorem energy_comparison {t : ℝ} (hA : (1-A).PosSemidef) (hB : B.IsHermitian)
    (tA : A.trace = 0) (tB : B.trace = 0)
    (h : (1-B).det ≤ (1-A).det) (hE : energy B ≤ 4 * t) (ht : 72 * t ≤ 1) :
    energy A ≤ 8 * t ∧ (1-A).PosDef := by
  have hb := pos_of_energy hB (by linarith)
  have ha := hA.posDef_iff_det_ne_zero.mpr (hb.det_pos.trans_le h).ne'
  have hm := Real.log_le_log hb.det_pos h
  have hs := deficit_small hB tB (by linarith)
  exact ⟨by linarith [deficit_large ha tA (by linarith)],ha⟩

end TreeCounts
