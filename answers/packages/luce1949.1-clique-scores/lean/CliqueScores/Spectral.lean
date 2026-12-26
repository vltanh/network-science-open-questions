module

public import CliqueScores.Scalar
import Mathlib.Tactic.Ring

public section

open Matrix

namespace CliqueScores

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S A U : Matrix V V ℝ} {v : V → ℝ} {s R : ℝ}

private lemma eigen_pow (h : A *ᵥ v = s • v) (k : ℕ) :
    A ^ k *ᵥ v = (s ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

/-- On each eigenline the state consists of the estimate and a nonnegative power. -/
theorem state_eigen (h : S *ᵥ v = s • v) (d : ℕ) (R : ℝ) (k : ℕ) :
    (run id (S ^ (d + 1)) d R k).1 *ᵥ v = (s * factor d R s k) • v ∧
    (run id (S ^ (d + 1)) d R k).2 *ᵥ v = (factor d R s k ^ (d + 1)) • v := by
  induction k with
  | zero =>
    simp only [run, id_eq, factor, smul_mulVec, eigen_pow h, eigen_pow (eigen_pow h _),
      smul_smul]
    constructor
    · rw [pow_succ]; congr 1; ring
    · rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm, mul_comm]
  | succ k ih =>
    let M := run id (S ^ (d + 1)) d R k
    let t := factor d R s k
    let c := (↑(d + 1) : ℝ)⁻¹
    have hg : gain (d + 1) M.2 *ᵥ v = (1 + c * (1 - t ^ (d + 1))) • v := by
      rw [gain, add_mulVec, one_mulVec, smul_mulVec, sub_mulVec, one_mulVec, ih.2,
        add_smul, one_smul, mul_smul, sub_smul, one_smul]
    rw [run, factor.eq_2]
    dsimp only [id_eq]
    constructor
    · rw [← mulVec_mulVec, hg, mulVec_smul, ih.1, smul_smul, step]
      change (_ * (s * t)) • v = (s * (t * (1 + c * (1 - t ^ (d + 1))))) • v
      congr 1
      ring
    · rw [← mulVec_mulVec, eigen_pow hg, mulVec_smul, ih.2, smul_smul, step, mul_pow, mul_comm]

lemma eigenbasis (hs : Sᵀ = S) :
    ∃ (U : Matrix V V ℝ) (e : V → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      ∀ j, S *ᵥ U.col j = e j • U.col j := by
  have h : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hs
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · intro j
    rw [h.eigenvectorUnitary_col_eq]
    exact h.mulVec_eigenvectorBasis j

lemma column_ne (hu : Uᵀ * U = 1) (j : V) : U.col j ≠ 0 := by
  intro hz
  have he : Uᵀ *ᵥ U.col j = Pi.single j 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, hu, one_mulVec]
  rw [hz, mulVec_zero] at he
  simpa using congrFun he j

omit [DecidableEq V] in
lemma eigen_bound (hr : ∀ i, ∑ j, |S i j| ≤ R) (hv : v ≠ 0)
    (h : S *ᵥ v = s • v) : |s| ≤ R := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  change v a ≠ 0 at ha
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨a, Finset.mem_univ a⟩
  apply le_of_mul_le_mul_right _ ((abs_pos.mpr ha).trans_le (hi a (Finset.mem_univ _)))
  calc
    _ = |(S *ᵥ v) i| := by rw [h, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ j, |S i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |S i j| * |v i| := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j hj) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)

private lemma quadratic (hu : U * Uᵀ = 1) {e : V → ℝ}
    (h : ∀ j, A *ᵥ U.col j = e j • U.col j) (z : V → ℝ) :
    z ⬝ᵥ A *ᵥ z = ∑ i, (Uᵀ *ᵥ z) i ^ 2 * e i := by
  have ha : A * U = U * diagonal e := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j) i
  have hb : A = U * diagonal e * Uᵀ := by
    rw [← ha, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [hb, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

/-- Error in any quadratic form, with an explicit spectral scale and tolerance. -/
theorem quadratic_error {d : ℕ} (hd : d ≠ 0) (he : Even d) (hs : Sᵀ = S)
    (hR : 0 < R) (hr : ∀ i, ∑ j, |S i j| ≤ R) {k : ℕ} {ε : ℝ}
    (hp : 0 ≤ ε) (hk : R ^ d * rate (d + 1) ^ k ≤ ε ^ d) (z : V → ℝ) :
    |z ⬝ᵥ estimate (S ^ (d + 1)) d R k *ᵥ z - z ⬝ᵥ S *ᵥ z| ≤ (z ⬝ᵥ z) * ε := by
  obtain ⟨U, e, hu, hv, h⟩ := eigenbasis hs
  have hid : z ⬝ᵥ z = ∑ i, (Uᵀ *ᵥ z) i ^ 2 := by
    have hi : ∀ j, (1 : Matrix V V ℝ) *ᵥ U.col j = (1 : ℝ) • U.col j := by simp
    simpa using quadratic hu (e := fun _ => 1) hi z
  let m := fun j => e j * factor d R (e j) k
  have hm : ∀ j, estimate (S ^ (d + 1)) d R k *ᵥ U.col j = m j • U.col j :=
    fun j => (state_eigen (h j) d R k).1
  rw [quadratic hu hm, quadratic hu h, hid, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hp hd).mp
  exact (scalar_error hd he hR (eigen_bound hr (column_ne hv i) (h i)) k).trans hk

end CliqueScores
