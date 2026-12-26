module

public import CliqueScores.Scores
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CliqueScores

variable {V : Type*} [Fintype V] [DecidableEq V] {S U A : Matrix V V ℝ}
    {R η : ℝ}

private lemma norm_diagonalized {e : V → ℝ} (hu : U * Uᵀ = 1) (hv : Uᵀ * U = 1)
    (h : ∀ j, A *ᵥ U.col j = e j • U.col j)
    (hR : 0 ≤ R) (he : ∀ j, |e j| ≤ R) : ‖A‖ ≤ R := by
  let u : unitary (Matrix V V ℝ) := ⟨U, by
    constructor <;> rw [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    · exact hv
    · exact hu⟩
  have ha : A * (u : Matrix V V ℝ) = (u : Matrix V V ℝ) * diagonal e := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j) i
  rw [← CStarRing.norm_mul_coe_unitary A u, ha, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hR).mpr fun i => (Real.norm_eq_abs _).trans_le (he i)

/-- Exact states have bounded Euclidean operator norms even for singular inputs. -/
theorem state_bounds (hs : Sᵀ = S) (hR : 0 < R)
    (hr : ∀ i, ∑ j, |S i j| ≤ R) {d : ℕ} (he : Even d) (k : ℕ) :
    ‖(run id (S ^ (d + 1)) d R k).1‖ ≤ R ∧
    ‖(run id (S ^ (d + 1)) d R k).2‖ ≤ 1 := by
  obtain ⟨U, e, hu, hv, h⟩ := eigenbasis hs
  have hb (j : V) : |e j| ≤ R := eigen_bound hr (column_ne hv j) (h j)
  have ht (j : V) := factor_interval he hR (hb j) k
  constructor
  · apply norm_diagonalized (e := fun j => e j * factor d R (e j) k) hu hv
      (fun j => (state_eigen (h j) d R k).1) hR.le
    intro j
    rw [abs_mul, abs_of_nonneg (ht j).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht j).2).trans (hb j)
  · apply norm_diagonalized (e := fun j => factor d R (e j) k ^ (d + 1)) hu hv
      (fun j => (state_eigen (h j) d R k).2) zero_le_one
    intro j
    rw [abs_of_nonneg (pow_nonneg (ht j).1 _)]
    exact pow_le_one₀ (ht j).1 (ht j).2

private lemma operator_of_entries (hη : 0 ≤ η) (h : ∀ i j, |A i j| ≤ η) :
    ‖A‖ ≤ Fintype.card V * η := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let q := (Fintype.card V : ℝ)
  have hz (i : V) : ∑ j, A i j ^ 2 ≤ q * η ^ 2 := by
    calc
      _ ≤ ∑ _j : V, η ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
      _ = _ := by simp [q]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  obtain ⟨v⟩ := x
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ _i : V, q * η ^ 2 * ∑ j, v j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v).trans
        (mul_le_mul_of_nonneg_right (hz i) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by simp [q]; ring

/-- Only the output of each matrix update is rounded. -/
theorem grid_bound (A : Matrix V V ℝ) {D : ℝ} (hD : 0 < D) :
    ‖grid D A - A‖ ≤ Fintype.card V * D⁻¹ := by
  apply operator_of_entries (by positivity)
  intro i j
  rw [Matrix.sub_apply, grid, Matrix.of_apply, div_sub' hD.ne',
    abs_div, abs_of_pos hD, abs_sub_comm]
  have h := abs_sub_round (D * A i j)
  rw [← one_div]
  exact div_le_div_of_nonneg_right (h.trans (by norm_num)) hD.le

lemma block_bound (A : Matrix V V ℝ) (C : Finset V) :
    |score A C| ≤ ‖A‖ * C.card := by
  let z : EuclideanSpace ℝ V := WithLp.toLp 2 (indicator C)
  have hn : ‖z‖ ^ 2 = C.card := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [z, Real.norm_eq_abs, dotProduct, sq] using indicator_norm C
  have ht := abs_real_inner_le_norm ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A) z) z
  have he : inner ℝ ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A) z) z = score A C := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [z, Matrix.toEuclideanCLM_toLp, indicator_score]
  rw [he] at ht
  refine ht.trans ?_
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A‖ * ‖z‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by rw [← Matrix.cstar_norm_def, mul_assoc, ← sq, hn]

end CliqueScores
