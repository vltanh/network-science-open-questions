module

public import TreeCounts.Model

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ}

lemma lap_zero (A : Matrix V V ℝ) (i : V) : ∑ j, lap A i j = 0 := by
  simp [lap, sum_sub_distrib, Matrix.diagonal_apply, degree]

lemma lap_psd_of (hs : A.IsHermitian) (hn : ∀ i j, 0 ≤ A i j) : (lap A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_diagonal _).sub hs) fun v => ?_
  have he : ∑ i, ∑ j, A i j * (v j)^2 = ∑ i, ∑ j, A i j * (v i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (· * v i ^2) (hs.apply i j)
  have ht : 0 ≤ ∑ i, ∑ j, (A i j * (v i)^2 + A i j * (v j)^2 -
      2 * (v i * (A i j * v j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    nlinarith only [mul_nonneg (hn i j) (sq_nonneg (v i - v j))]
  simp only [sum_sub_distrib,sum_add_distrib] at ht
  rw [he] at ht
  have heq : star v ⬝ᵥ (lap A) *ᵥ v =
      ∑ i, ∑ j, (A i j * (v i)^2 - v i * (A i j * v j)) := by
    simp only [lap,sub_mulVec,mulVec_diagonal, dotProduct,Pi.star_apply,star_trivial,
      Pi.sub_apply,degree, mul_sub,sum_sub_distrib]
    simp only [mulVec,dotProduct,mul_sum,sum_mul]
    ring_nf
    simp_rw [show ∀ i j, v i^2 * A i j = A i j * v i^2 from fun _ _ => mul_comm _ _]
    ring
  rw [heq]
  simp only [sum_sub_distrib,← mul_sum] at ht ⊢
  linarith

lemma lap_psd (ha : Feasible p A) : (lap A).PosSemidef :=
  lap_psd_of ha.symm ha.nonneg

lemma scale_eq (hp : ∀ i, 0 < p i) (ha : Feasible p A) :
    diagonal p * (1 - deviation p A) * diagonal p =
    lap A + (total p)⁻¹ • vecMulVec (fun i => p i^2) (fun i => p i^2) := by
  ext i j
  simp only [mul_diagonal,diagonal_mul, Matrix.sub_apply, Matrix.add_apply,Matrix.smul_apply,
    vecMulVec_apply,smul_eq_mul,lap,Matrix.diagonal_apply, Matrix.one_apply,
    deviation, Matrix.of_apply,ha.rows]
  have hi := hp i
  have hj := hp j
  have ht := total_pos hp i
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,ha.loopless,(centre_feasible p).loopless,centre_degree p i hp]
    field_simp
    ring
  simp [centre,h]
  field_simp
  ring

lemma normalized_psd (hp : ∀ i, 0 < p i) (ha : Feasible p A) :
    (1 - deviation p A).PosSemidef := by
  have hz : 0 ≤ (total p)⁻¹ := inv_nonneg.mpr (sum_nonneg fun _ _ => sq_nonneg _)
  have hg := (Matrix.posSemidef_vecMulVec_self_star (fun i => p i^2)).smul hz
  rw [star_trivial] at hg
  have h := ((lap_psd ha).add hg).mul_mul_conjTranspose_same (diagonal (fun i => (p i)⁻¹))
  have hc : diagonal (fun i => (p i)⁻¹) * diagonal p = 1 := by
    rw [diagonal_mul_diagonal]
    simp [fun i => inv_mul_cancel₀ (hp i).ne']
  have hc' : diagonal p * diagonal (fun i => (p i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [fun i => mul_inv_cancel₀ (hp i).ne']
  rw [← scale_eq hp ha, (isHermitian_diagonal _).eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hc,one_mul,Matrix.mul_assoc,hc',mul_one] at h
  exact h

theorem normalized_count (hp : ∀ i, 0 < p i) (ha : Feasible p A) (h : V) :
    total p * count h A = (1 - deviation p A).det * (∏ i, p i)^2 := by
  have hu : ∑ i, ((total p)⁻¹ • (fun i => p i^2)) i = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ (total_pos hp h).ne'
  have he := congrArg Matrix.det (scale_eq hp ha)
  rw [← smul_vecMulVec, det_rank_one h _ _ hu (lap_psd ha).isHermitian (lap_zero _),
    det_mul,det_mul,det_diagonal] at he
  unfold count
  change (∑ i, p i^2) * _ = _
  rw [← he]
  ring

lemma compare_counts (hp : ∀ i, 0 < p i) (ha : Feasible p A)
    (hb : Feasible p B) (h : V) :
    count h A ≤ count h B ↔ (1 - deviation p A).det ≤ (1 - deviation p B).det := by
  have hq : 0 < (∏ i, p i)^2 := pow_pos (prod_pos (fun i _ => hp i)) _
  rw [← mul_le_mul_iff_right₀ (total_pos hp h), normalized_count hp ha,
    normalized_count hp hb, mul_le_mul_iff_left₀ hq]

end TreeCounts
