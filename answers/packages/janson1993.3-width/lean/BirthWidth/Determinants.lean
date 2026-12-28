module

public import BirthWidth.Blocks

@[expose] public section
open Finset Filter Function Real Topology Matrix
open scoped Classical
noncomputable section

namespace BirthWidth


lemma rising_pow {ι : Type} [Fintype ι] [LinearOrder ι] (K : Matrix ι ι ℝ)
    (hK : rising K) {d : ℕ} (hd : 0 < d) : rising (K^d) := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    by_cases h : d = 0
    · simpa [h]
    intro i j hj
    rw [pow_succ, Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    rcases le_total k i with hk | hk
    · rw [ih (Nat.pos_of_ne_zero h) i k hk, zero_mul]
    · rw [hK k j (hj.trans hk), mul_zero]

lemma det_rising {ι : Type} [Fintype ι] [LinearOrder ι] {K : Matrix ι ι ℝ}
    (hK : rising K) : det (1 - K) = 1 := by
  have h : (1 - K).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [hij.ne', hK i j hij.le]
  rw [Matrix.det_of_isUpperTriangular h]
  exact prod_eq_one fun i _ => by simp [hK i i le_rfl]

lemma det_row {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    det (1 + vecMulVec (fun _ => 1) w) = 1 + ∑ i, w i := by
  have he : vecMulVec (fun _ => 1) w =
      replicateCol Unit (fun _ : ι => (1:ℝ)) * replicateRow Unit w := by
    ext
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [he, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

/-- Determinant of a finite triangular birth chain. See `lem:flow`. -/
theorem flow {ι : Type} [Fintype ι] [LinearOrder ι] (K : Matrix ι ι ℝ) (v w : ι → ℝ)
    (d : ℕ) (hd : 0 < d) (hK : rising K) (hw : w = v + w ᵥ* K) :
    sectionDet K v d = 1 + ∑ i, w i := by
  have hv : v = w ᵥ* (1 - K) := by
    rw [vecMul_sub, vecMul_one, eq_sub_iff_add_eq]
    exact hw.symm
  have he : (1 - K) * powerSum K d = 1 - K^d := by
    rw [show 1 - K = -(K - 1) by simp, neg_mul, powerSum, mul_geom_sum, neg_sub]
  unfold sectionDet
  rw [hv, vecMul_vecMul, he, ← vecMulVec_mul]
  rw [show 1 - K^d + vecMulVec (fun _ => 1) w * (1 - K^d) =
      (1 + vecMulVec (fun _ => 1) w) * (1 - K^d) by rw [add_mul, one_mul]]
  rw [det_mul, det_rising (rising_pow K hK hd), det_row, mul_one]

lemma quiet_pos (n : ℕ) : 0 < quiet n := by
  apply prod_pos
  intro i _
  unfold rate alpha
  positivity

/-- Limit under the finite survival identities. See `thm:finite`. -/
theorem sectionLimit (ι : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, LinearOrder (ι n)]
    (K : ∀ n, Matrix (ι n) (ι n) ℝ) (v w : ∀ n, ι n → ℝ) (d : ℕ) (hd : 0 < d)
    (hK : ∀ n, rising (K n)) (hw : ∀ n, w n = v n + w n ᵥ* K n)
    (P : ℝ) (hP : Tendsto (fun n => quiet n * (1 + ∑ i, w n i)) atTop (𝓝 P)) :
    Tendsto (fun n => sectionDet (K n) (v n) d) atTop (𝓝 (P/q)) := by
  refine (hP.div quietLimit (by unfold q; positivity)).congr fun n => ?_
  rw [flow (K n) (v n) (w n) d hd (hK n) (hw n)]
  exact mul_div_cancel_left₀ _ (quiet_pos n).ne'

/-- Finite form of the norm bound on weighted square sums. See `lem:schur`. -/
theorem weightedSchur {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ) (ν f : ι → ℝ) (A : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hν : ∀ i, 0 ≤ ν i) (hA : 0 ≤ A)
    (hr : ∀ i, ∑ j, K i j ≤ A) (hc : ∀ j, ∑ i, ν i * K i j ≤ ν j) :
    ∑ i, ν i * (K *ᵥ f) i ^ 2 ≤ A * ∑ i, ν i * f i ^ 2 := by
  have hh (i : ι) : (K *ᵥ f) i ^ 2 ≤ A * ∑ j, K i j * f j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => √(K i j))
      (fun j => √(K i j) * f j)
    have h1 (j : ι) : √(K i j) * (√(K i j) * f j) = K i j * f j := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (hK i j)]
    simp_rw [h1, mul_pow, Real.sq_sqrt (hK i _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hr i)
      (sum_nonneg fun j _ => mul_nonneg (hK i j) (sq_nonneg _)))
  calc
    _ ≤ ∑ i, ν i * (A * ∑ j, K i j * f j ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hν i)
    _ = A * ∑ j, (∑ i, ν i * K i j) * f j ^ 2 := by
      simp_rw [mul_left_comm (ν _) A, ← mul_sum]
      congr 1
      simp_rw [mul_sum, sum_mul, ← mul_assoc]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) hA

end BirthWidth
