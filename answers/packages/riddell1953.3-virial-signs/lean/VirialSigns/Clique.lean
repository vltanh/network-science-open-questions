module

public import VirialSigns.Triangle

/-! The marked-pair lower bound for the complete four-point diagram. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {W : α × α → ℝ}

private theorem split_cross (hw : BM W) {g : α × α → ℝ} (hg : BM g) :
    (∫ a : (α × α) × (α × α), g a.1 * cross W a.1 a.2 ∂(μ.prod μ).prod (μ.prod μ)) =
    ∫ a, g a * (common μ W a)^2 ∂μ.prod μ := by
  have hs : BM (fun a : (α × α) × (α × α) => g a.1 * cross W a.1 a.2) :=
    (hg.comp measurable_fst).mul (cross_bm hw)
  rw [integral_prod _ hs.int]
  apply integral_congr_ae
  filter_upwards with a
  rw [integral_const_mul, pow_two]
  let u := fun x => W (a.1,x)*W (a.2,x)
  exact congrArg (fun t : ℝ => g a * t) (integral_prod_mul (μ := μ) (ν := μ) u u)

private theorem split_other (hw : BM W) (hs : ∀ x y, W (x,y) = W (y,x)) :
    (∫ a : (α × α) × (α × α), W a.2 * cross W a.1 a.2 ∂(μ.prod μ).prod (μ.prod μ)) =
    ∫ a, W a * (common μ W a)^2 ∂μ.prod μ := by
  rw [← split_cross μ hw hw]
  conv_rhs => rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with a
  rcases a with ⟨⟨x,y⟩,⟨z,t⟩⟩
  dsimp only [Prod.swap, cross]
  rw [hs x z, hs x t, hs y z, hs y t]
  ring

private theorem clique_difference (hw : BM W) (hs : ∀ x y, W (x,y) = W (y,x))
    (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) :
    (∫ a, W a * (common μ W a)^2 ∂μ.prod μ) -
      (∫ a, (1-W a)*(common μ W a)^2 ∂μ.prod μ) ≤ clique μ W := by
  let M := μ.prod μ
  have hcross : BM (fun a : (α × α) × (α × α) => cross W a.1 a.2) := cross_bm hw
  have left : BM (fun a : (α × α) × (α × α) => W a.1) := hw.comp measurable_fst
  have right : BM (fun a : (α × α) × (α × α) => W a.2) := hw.comp measurable_snd
  have i₁ := (right.mul hcross).int (μ := M.prod M)
  have i₂ := (((BM.const 1).sub left).mul hcross).int (μ := M.prod M)
  rw [← split_other μ hw hs, ← split_cross μ hw ((BM.const 1).sub hw),
    ← integral_sub i₁ i₂]
  apply integral_mono (i₁.sub i₂) ((left.mul right).mul hcross).int
  intro a
  change W a.2 * cross W a.1 a.2 - (1-W a.1)*cross W a.1 a.2 ≤ W a.1*W a.2*cross W a.1 a.2
  have c0 : 0 ≤ cross W a.1 a.2 :=
    mul_nonneg (mul_nonneg (hr _).1 (hr _).1) (mul_nonneg (hr _).1 (hr _).1)
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ c0
  nlinarith only [mul_nonneg (sub_nonneg.mpr (hr a.1).2) (sub_nonneg.mpr (hr a.2).2)]

private theorem separated (hw : BM W) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1)
    (hy : 0 < pair μ W) :
    (∫ a, (1-W a)*(common μ W a)^2 ∂μ.prod μ) ≤
      wedge μ W * mass μ - (wedge μ W)^2 / pair μ W := by
  have hd := degree_bm μ hw
  have h₁ : (∫ a, (1-W a)*(common μ W a)^2 ∂μ.prod μ) ≤
      ∫ a, (1-W a)*(degree μ W a.1)^2 ∂μ.prod μ := by
    apply integral_mono (((BM.const 1).sub hw).mul (common_bm μ hw).sq).int
      (((BM.const 1).sub hw).mul (hd.sq.comp measurable_fst)).int
    intro a
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (common_nonneg μ hr a) (common_le μ hw hr a) 2)
      (sub_nonneg.mpr (hr a).2)
  have h₂ := BM.weighted_square hd hd (degree_nonneg μ hr) ((degree_sum μ hw).symm ▸ hy :
    0 < ∫ x, degree μ W x ∂μ)
  rw [degree_sum μ hw] at h₂
  simp only [← pow_two] at h₂
  refine h₁.trans ?_
  simp only [sub_mul,one_mul]
  rw [integral_sub (hd.sq.comp measurable_fst).int (hw.mul (hd.sq.comp measurable_fst)).int,
    first_moment μ (fun x => degree μ W x ^ 2), weighted_degree μ hw hd.sq]
  exact sub_le_sub_left h₂ _

/-- A clique lower bound in terms of the common-neighbor and edge moments.
The finite measure can be continuous or atomic. -/
theorem clique_lower (W : α × α → ℝ) (hmeas : Measurable W)
    (hs : ∀ x y, W (x,y) = W (y,x)) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1)
    (hy : 0 < pair μ W) :
    (triangle μ W)^2 / pair μ W - mass μ * wedge μ W +
      (wedge μ W)^2 / pair μ W ≤ clique μ W := by
  have hw := BM.bounded hmeas hr
  have h₁ := BM.weighted_square hw (common_bm μ hw) (fun a => (hr a).1) hy
  have h₂ := separated μ hw hr hy
  have h₃ := clique_difference μ hw hs hr
  change (triangle μ W)^2 / pair μ W ≤ _ at h₁
  linarith only [h₁,h₂,h₃]

end

end VirialSigns
