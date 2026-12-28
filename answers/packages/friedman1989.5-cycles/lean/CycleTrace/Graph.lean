module

public import CycleTrace.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

/-- A positive test vector bounds a positive eigenvalue. See `lem:comparison`. -/
theorem comparison {E : Type} [Fintype E] [Nonempty E] (N : E → Finset E)
    (f w : E → ℝ) (a b : ℝ) (hf : ∀ e, 0 < f e) (hw : ∀ e, 0 < w e)
    (he : ∀ e, ∑ j ∈ N e, f j = a * f e)
    (hu : ∀ e, ∑ j ∈ N e, w j ≤ b * w e) : a ≤ b := by
  obtain ⟨e, _, hmax⟩ := exists_max_image univ (fun j => f j / w j) univ_nonempty
  have hr : 0 < f e / w e := div_pos (hf _) (hw _)
  apply le_of_mul_le_mul_right _ (hf e)
  calc
    a * f e = ∑ j ∈ N e, f j := (he e).symm
    _ ≤ ∑ j ∈ N e, f e / w e * w j :=
      sum_le_sum fun j _ => (div_le_iff₀ (hw j)).mp (hmax j (mem_univ j))
    _ ≤ f e / w e * (b * w e) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hu e) hr.le
    _ = b * f e := by
      have hne := (hw e).ne'
      field_simp

/-- The local surplus bound gives the sharp degree estimate. See `lem:degree`. -/
theorem degreeBound {E : Type} [Fintype E] [Nonempty E] (N : E → Finset E)
    (f : E → ℝ) (a : ℝ) (i : ℕ) (hf : ∀ e, 0 < f e)
    (he : ∀ e, ∑ j ∈ N e, f j = a * f e)
    (hp : ∀ e, 0 < (N e).card)
    (hs : ∀ e, ∀ j ∈ N e, (N e).card + (N j).card ≤ 2*i+2) :
    a ≤ (i : ℝ)+1 := by
  let w (e : E) := Real.sqrt (N e).card
  have hw : ∀ e, 0 < w e := fun e => Real.sqrt_pos.mpr (by exact_mod_cast hp e)
  have hsq : ∀ e, w e ^ 2 = (N e).card := fun e => Real.sq_sqrt (by positivity)
  apply comparison N f w a (i+1) hf hw he
  intro e
  apply le_of_mul_le_mul_left _ (hw e)
  rw [mul_sum]
  calc
    ∑ j ∈ N e, w e * w j ≤ ∑ _ ∈ N e, ((i : ℝ)+1) := by
      apply sum_le_sum
      intro j hj
      have hg : ((N e).card : ℝ) + (N j).card ≤ 2*(i : ℝ)+2 := by
        exact_mod_cast hs e j hj
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [mul_pow, hsq, hsq]
      have hk := pow_le_pow_left₀ (by positivity) hg 2
      nlinarith [sq_nonneg (((N e).card : ℝ) - (N j).card)]
    _ = w e * (((i : ℝ)+1) * w e) := by
      rw [sum_const, nsmul_eq_mul, ← hsq]
      ring

end CycleTrace
