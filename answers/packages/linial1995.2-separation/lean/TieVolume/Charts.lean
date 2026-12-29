module

public import TieVolume.Chamber

@[expose] public section
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace TieVolume

variable {d k l : ℕ}

theorem productVolume (S : Set (Coord k)) (T : Set (Coord k)) (W : Set (Coord l)) :
    volume.real (S ×ˢ T ×ˢ W) = volume.real S * (volume.real T * volume.real W) := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Measure.volume_eq_prod (Coord k) (Coord l), measureReal_prod_prod]

local instance productHaar : (volume : Measure (Space k l)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod (Coord k) (Coord l)]
  apply Measure.prod.instIsAddHaarMeasure

private theorem shiftImage (S : Set (Space k l)) (v : Space k l) :
    volume ((fun z => v+z) '' S) = volume S := by
  rw [← measure_preimage_add volume v ((fun z => v+z) '' S)]
  rw [Set.preimage_image_eq _ (add_right_injective v)]

private theorem affineVolume (V : Space k l →ₗ[ℝ] Space k l) (v : Space k l)
    (S : Set (Space k l)) :
    volume.real ((fun z => v + V z) '' S) = |LinearMap.det V| * volume.real S := by
  rw [show (fun z => v + V z) = (fun w => v+w) ∘ ⇑V from rfl,
    Set.image_comp, measureReal_def, shiftImage, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]

/-- Each affine chart costs a product of determinants and a reciprocal factorial. See `lem:chart`. -/
theorem chartVolume (k l : ℕ) (P : Set (Coord k)) (r : ℝ) (hr : 0 ≤ r)
    (A B : Coord k →ₗ[ℝ] Coord k)
    (U : Space k l →ₗ[ℝ] Space k l) (v : Space k l) (hU : |LinearMap.det U| = 1) :
    (k.factorial : ℝ) * volume.real (chart P r A B U v) ≤
      |LinearMap.det A| * |LinearMap.det B| * volume.real P * r^l := by
  let V := U.comp (A.prodMap (B.prodMap (LinearMap.id : Coord l →ₗ[ℝ] Coord l)))
  have hv : |LinearMap.det V| = |LinearMap.det A| * |LinearMap.det B| := by
    rw [show V = U.comp _ from rfl, LinearMap.det_comp, LinearMap.det_prodMap,
      LinearMap.det_prodMap, LinearMap.det_id, mul_one, abs_mul, hU, one_mul, abs_mul]
  change _ * volume.real ((fun z => v + V z) '' (chamber k ×ˢ P ×ˢ box l r)) ≤ _
  rw [affineVolume V, hv, productVolume, boxVolume l r hr]
  calc
    _ = ((k.factorial : ℝ) * volume.real (chamber k)) *
        (|LinearMap.det A| * |LinearMap.det B| * volume.real P * r^l) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (orderedVolume k)

end TieVolume
