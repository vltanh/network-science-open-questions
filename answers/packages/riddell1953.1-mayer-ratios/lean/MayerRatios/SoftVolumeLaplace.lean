module

public import MayerRatios.SoftVolumeKernel

@[expose] public section

namespace MayerRatios.Soft.Ordered

open Filter MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {r : ℝ}

lemma tail_integral (hr : 0 < r) : (∫ L, Gap.tailExp r 0 L) = r⁻¹ := by
  rw [Gap.tail_integral hr, neg_zero, zero_mul, Real.exp_zero, one_div]

lemma fiber (f : Space 1 → ℝ) (p : ℝ → ℝ) (r : ℝ) (n : ℕ) (y : ℝ) :
    (∫ L, slice f r p n y L) =
      Gap.tailExp r 0 y * p y * ∫ L, scaled f r (place f p y) n L := by
  unfold slice
  rw [integral_const_mul, integral_sub_right_eq_self]

/-- The integral over the remaining length is bounded uniformly in the new state.
The exponential of the first gap gives an integrable majorant. -/
lemma slice_integrable (hf : Law f) (hp : Boundary p) (hr : 0 < r) (n : ℕ)
    (hi : ∀ q, Boundary q → Integrable (scaled f r q n) volume)
    (hb : ∀ q, Boundary q → (∫ L, scaled f r q n L) ≤ r⁻¹ ^ (n+1)) :
    Integrable (Function.uncurry (slice f r p n)) (volume.prod volume) ∧
      (∫ y, ∫ L, slice f r p n y L) ≤ r⁻¹ ^ (n+2) := by
  have hm := slice_meas hf hp r n
  have hu : (fun y => ∫ L, slice f r p n y L) ≤
      fun y => Gap.tailExp r 0 y * r⁻¹ ^ (n+1) := by
    intro y
    dsimp only
    rw [fiber]
    exact (mul_le_mul_of_nonneg_left (hb _ (hp.next hf y))
      (mul_nonneg (tail_nonneg _ _) (hp.bounds _).1)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (tail_nonneg _ _) (hp.bounds _).2) (by positivity))
  have ht := (Gap.tail_integrable hr 0).mul_const (r⁻¹ ^ (n+1))
  have hv : Integrable (fun y => ∫ L, slice f r p n y L) volume :=
    ht.mono_nonneg (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
      (.of_forall fun y => integral_nonneg (slice_nonneg hf hp r n y)) (.of_forall hu)
  refine ⟨(integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩, ?_⟩
  · exact .of_forall fun y => ((hi _ (hp.next hf y)).comp_sub_right y).const_mul
      (Gap.tailExp r 0 y * p y)
  · refine hv.congr (.of_forall fun y => integral_congr_ae (.of_forall fun L => ?_))
    exact (Real.norm_of_nonneg (slice_nonneg hf hp r n y L)).symm
  exact (integral_mono hv ht hu).trans_eq (by
    rw [integral_mul_const, tail_integral hr, pow_succ' _ (n+1)])

/-- After fixing the boundary state the empty final interval contributes one
inverse power of the Laplace parameter. -/
lemma laplace (hf : Law f) (hr : 0 < r) (n : ℕ) (hp : Boundary p) :
    Integrable (scaled f r p n) volume ∧
      (∫ L, scaled f r p n L) ≤ r⁻¹ ^ (n+1) ∧
      (∫ L, scaled f r p n L) = r⁻¹ * walk f r n p := by
  induction n generalizing p with
  | zero =>
    have he : scaled f r p 0 = Gap.tailExp r 0 := by
      funext L
      rw [scaled, empty, mul_one]
    rw [he, tail_integral hr, walk, mul_one, pow_one]
    exact ⟨Gap.tail_integrable hr _, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hi,hb⟩ := slice_integrable hf hp hr n
      (fun _ h => (ih h).1) (fun _ h => (ih h).2.1)
    rw [split_first hf hp, ← integral_integral_swap hi]
    refine ⟨hi.integral_prod_right, hb, ?_⟩
    rw [walk, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [fiber, (ih (hp.next hf y)).2.2, Gap.tailExp]
    by_cases hy : y ∈ Set.Ici (0:ℝ)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      ring
    simp [hy]

end
end MayerRatios.Soft.Ordered
