module

public import GraphExtrema.Recurrence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GraphExtrema

variable {V : Type}

/-- A functional attaining a distance of two is constant on common neighbors. See `lem:separate`. -/
theorem separate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (h : ‖a - b‖ = 2) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f (a - b) = 2 ∧
      ∀ x, ‖a - x‖ ≤ 1 → ‖x - b‖ ≤ 1 → f x = f a - 1 := by
  obtain ⟨f, hf, he⟩ := exists_dual_vector ℝ (a - b) (by rw [h]; norm_num)
  have hi : f (a - b) = 2 := by simpa [h] using he
  refine ⟨f, hf, hi, ?_⟩
  intro x ha hb
  have hup (u v : E) (hu : ‖u - v‖ ≤ 1) : f u - f v ≤ 1 := by
    have hn := f.le_opNorm (u - v)
    rw [hf, one_mul, Real.norm_eq_abs, map_sub] at hn
    exact (le_abs_self _).trans (hn.trans hu)
  rw [map_sub] at hi
  linarith only [hi, hup _ _ ha, hup _ _ hb]

end GraphExtrema
