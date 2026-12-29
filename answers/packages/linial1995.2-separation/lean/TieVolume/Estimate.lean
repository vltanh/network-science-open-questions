module

public import TieVolume.Charts

@[expose] public section
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace TieVolume

variable {d k l : ℕ}

private theorem chartFinite (P : Set (Coord k)) (r : ℝ) (hp : IsCompact P)
    (A B : Coord k →ₗ[ℝ] Coord k) (U : Space k l →ₗ[ℝ] Space k l)
    (v : Space k l) : volume (chart P r A B U v) ≠ ⊤ := by
  let T := U.comp (A.prodMap (B.prodMap (LinearMap.id : Coord l →ₗ[ℝ] Coord l)))
  have hs : IsCompact ((fun z => v + T z) '' (box k 1 ×ˢ P ×ˢ box l r)) :=
    ((boxCompact k 1).prod (hp.prod (boxCompact l r))).image
      (continuous_const.add T.continuous_of_finiteDimensional)
  have hu : chart P r A B U v ⊆ (fun z => v + T z) '' (box k 1 ×ˢ P ×ˢ box l r) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1.1, hz.2⟩, rfl⟩
  exact (lt_of_le_of_lt (measure_mono hu) hs.measure_lt_top).ne

/-- Comparing volume with affine tie charts gives a bound on the offset range. See `thm:comparison`. -/
theorem comparison (k l : ℕ) (ι : Type) [Fintype ι] (Q : Set (Coord k))
    (P : ι → Set (Coord k)) (A B : ι → Coord k →ₗ[ℝ] Coord k)
    (U : ι → Space k l →ₗ[ℝ] Space k l) (v : ι → Space k l)
    (r D N W : ℝ) (hr : 0 < r) (hd : 0 ≤ D)
    (hp : ∀ i, IsCompact (P i)) (hu : ∀ i, |LinearMap.det (U i)| = 1)
    (hb : ∀ i, |LinearMap.det (A i)| * |LinearMap.det (B i)| ≤ D)
    (hw : ∑ i, volume.real (P i) ≤ N * W)
    (hc : (Q ×ˢ box k r ×ˢ box l r) ≤ᵐ[volume]
      ⋃ i, chart (P i) r (A i) (B i) (U i) (v i)) :
    (k.factorial : ℝ) * volume.real Q * r^k ≤ D * N * W := by
  let C := fun i => chart (P i) r (A i) (B i) (U i) (v i)
  have hfin : volume (⋃ i, C i) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_iUnion_le C) ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ =>
      (chartFinite _ _ (hp i) (A i) (B i) (U i) (v i)).lt_top
  have hle : volume.real (Q ×ˢ box k r ×ˢ box l r) ≤ ∑ i, volume.real (C i) :=
    (ENNReal.toReal_mono hfin (measure_mono_ae hc)).trans (measureReal_iUnion_fintype_le C)
  rw [productVolume, boxVolume k r hr.le, boxVolume l r hr.le] at hle
  apply le_of_mul_le_mul_right _ (pow_pos hr l)
  calc
    _ = (k.factorial : ℝ) * (volume.real Q * (r^k * r^l)) := by ring
    _ ≤ (k.factorial : ℝ) * ∑ i, volume.real (C i) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ ∑ i, D * volume.real (P i) * r^l := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => (chartVolume k l _ r hr.le _ _ _ _ (hu i)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hb i) (by positivity)) (by positivity)
    _ = D * (∑ i, volume.real (P i)) * r^l := by rw [← sum_mul, ← mul_sum]
    _ ≤ D * (N*W) * r^l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hd) (by positivity)
    _ = _ := by ring

end TieVolume
