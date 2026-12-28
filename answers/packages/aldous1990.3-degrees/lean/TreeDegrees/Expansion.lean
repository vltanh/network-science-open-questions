module

public import TreeDegrees.Parents

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

variable {a b : ℕ}

private def weighted (G : Network a b) (x : ℝ) (i : V a b) (p : Option (V a b)) :
    V a b → ℝ := fun j => (arc G i p).eval x * row i p j

private lemma rowSum (G : Network a b) (x : ℝ) (i : V a b) :
    grounded G x i = ∑ p, weighted G x i p := by
  funext j
  simp only [Finset.sum_apply, Fintype.sum_option, weighted, arc, eval_mul, eval_C, eval_X,
    row, ↓reduceIte, mul_sub, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, sum_ite_eq', mem_univ, grounded, lap, Matrix.add_apply,
    Matrix.sub_apply, diagonal_apply]
  by_cases h : i = j <;> simp [h]
  ring

/-- The marked parent polynomial is the determinant of the grounded Laplacian. See `thm:ground`. -/
theorem matrixTree (a b : ℕ) (G : Network a b) (x : ℝ) :
    (trees G).eval x = (grounded G x).det := by
  let D := (detRowAlternating (n := V a b) (R := ℝ)).toMultilinearMap
  have h : (grounded G x).det = D (fun i => ∑ p, weighted G x i p) := by
    change D (grounded G x) = _
    exact congrArg D (funext (rowSum G x))
  rw [h, D.map_sum (weighted G x), trees, eval_finsetSum]
  apply sum_congr rfl
  intro f _
  change eval x (if Rooted f then ∏ i, arc G i (f i) else 0) =
    (Matrix.of fun i j => (arc G i (f i)).eval x * parentMatrix f i j).det
  rw [det_mul_column, parentDet]
  split <;> simp [eval_prod]

lemma treesZero (G : Network a b) : (trees G).eval 0 = 0 := by
  unfold trees
  rw [eval_finsetSum]
  apply sum_eq_zero
  intro f _
  split
  next hf =>
    have hu : (univ : Finset (V a b)).Nonempty := ⟨Sum.inl 0, mem_univ _⟩
    obtain ⟨i, hi, hout⟩ := hf univ hu
    have hnone : f i = none := by
      cases he : f i with
      | none => rfl
      | some k => exact (hout k (mem_univ k) he).elim
    rw [eval_prod]
    exact prod_eq_zero hi (by simp [hnone, arc])
  next => simp

end TreeDegrees
