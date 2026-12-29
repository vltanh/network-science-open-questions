module

public import RandomMetric.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RandomMetric

variable {V : Type}

/-- Common neighbors force zeros in a low-rank matrix. See `thm:obstruction`. -/
theorem obstruction {E I : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u v : I → E) (F : I → I → Prop)
    (h : ∀ i, ‖u i - v i‖ = 2)
    (hF : ∀ i j, F i j → ‖u i - u j‖ ≤ 1 ∧ ‖u j - v i‖ ≤ 1) :
    Fits F (Module.finrank ℝ E + 1) := by
  have hs (i : I) : ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f (u i - v i) = 2 := by
    obtain ⟨f, hn, he⟩ := exists_dual_vector ℝ (u i - v i) (by rw [h]; norm_num)
    exact ⟨f, hn, by simpa [h] using he⟩
  choose f hf he using hs
  have hbound (i : I) (x y : E) (hx : ‖x - y‖ ≤ 1) : f i x - f i y ≤ 1 := by
    have hb := (f i).le_opNorm (x - y)
    rw [hf, one_mul, Real.norm_eq_abs, map_sub] at hb
    exact (le_abs_self _).trans (hb.trans hx)
  let R : E × ℝ →ₗ[ℝ] (I → ℝ) := {
    toFun := fun z i => f i z.1 + z.2 * (1 - f i (u i))
    map_add' := by
      intro x y
      funext i
      simp
      ring
    map_smul' := by
      intro t z
      funext i
      simp
      ring }
  refine ⟨fun i j => R (u j, 1) i, ?_, ?_, R.range, ?_, fun j => ⟨(u j, 1), rfl⟩⟩
  · intro i
    change f i (u i) + 1 * (1 - f i (u i)) = 1
    ring
  · intro i j hij
    obtain ⟨ha, hb⟩ := hF i j hij
    have e := he i
    rw [map_sub] at e
    change f i (u j) + 1 * (1 - f i (u i)) = 0
    linarith only [hbound i _ _ ha, hbound i _ _ hb, e]
  · simpa [Module.finrank_prod] using R.finrank_range_le

end RandomMetric
