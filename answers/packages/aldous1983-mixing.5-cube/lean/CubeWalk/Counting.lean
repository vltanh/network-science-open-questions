module

public import CubeWalk.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

set_option maxHeartbeats 3000000 in
/-- Local transition counts on a nonidentity syllable. See `lem:axis`. -/
theorem axisTable (face : Bool) (z : Axis) (hz : z ≠ 0) :
    row face z = if face then (if first face z then (1, 2, 3) else (0, 2, 4))
      else (if first face z then (1, 4, 4) else (0, 6, 3)) := by
  revert face z hz
  decide +kernel

/-- Shortening witnesses give a representative in the surviving set. See `lem:descent`. -/
theorem descent {W G : Type} (f : W → G) (r : W → ℕ) (A B E : Finset W)
    (h : ∀ x ∈ A, x ∉ B → ∃ y ∈ A, f y = f x ∧ r y < r x)
    (he : ∀ x ∈ E, ∃ y ∈ A, f y = f x) :
    E.image f ⊆ B.image f := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
  obtain ⟨y, hy, hyx⟩ := he x hx
  have ne : (A.filter fun z => f z = f x).Nonempty :=
    ⟨y, mem_filter.mpr ⟨hy, hyx⟩⟩
  obtain ⟨u, hu, low⟩ := exists_min_image _ r ne
  obtain ⟨ha, hu⟩ := mem_filter.mp hu
  refine mem_image.mpr ⟨u, ?_, hu⟩
  by_contra notin
  obtain ⟨v, hv, hvu, hlt⟩ := h u ha notin
  exact hlt.not_ge (low v (mem_filter.mpr ⟨hv, hvu.trans hu⟩))

/-- The image of the surviving words supports the selected paths. See `thm:event`. -/
theorem imageTest {W G Ω : Type} [Fintype Ω] [Fintype G] (f : W → G)
    (x : Ω → W) (r : W → ℕ) (A B : Finset W) (E : Finset Ω)
    (h : ∀ u ∈ A, u ∉ B → ∃ v ∈ A, f v = f u ∧ r v < r u)
    (he : ∀ i ∈ E, ∃ v ∈ A, f v = f (x i)) :
    ∃ D : Finset G, (#E : ℝ) / Fintype.card Ω - (#B : ℝ) / Fintype.card G ≤
      (#(univ.filter fun i => f (x i) ∈ D) : ℝ) / Fintype.card Ω - (#D : ℝ) / Fintype.card G := by
  have cover := descent f r A B (E.image x) h (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact he i hi)
  refine ⟨B.image f, sub_le_sub ?_ ?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, cover (mem_image_of_mem f (mem_image_of_mem x hi))⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_image_le : #(B.image f) ≤ #B)

/-- Exact margins over the distance threshold for both walk laws. See `lem:cutoffs`. -/
theorem cutoffs :
    threshold < 23 / 125 ∧
    (23 : ℝ) / 125 <
      (191066489698833079890104917534707 + 13299010058274443225256385563954) / 27^23 -
        1611804761036441301 / 43252003274489856000 ∧
    (23 : ℝ) / 125 <
      (5404214939153379157497247432704 + 36826717524924841716448018432) / 18^25 -
        1802463294373129352 / 43252003274489856000 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold threshold
  rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.exp 1)]
  linarith [Real.exp_one_gt_d9]

end CubeWalk
