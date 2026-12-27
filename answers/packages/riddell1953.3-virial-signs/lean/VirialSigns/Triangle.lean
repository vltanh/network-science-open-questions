module

public import VirialSigns.Bounds

/-! Triangle moments for a symmetric measurable bond between zero and one. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {W : α × α → ℝ}

theorem first_moment (f : α → ℝ) :
    (∫ a, f a.1 ∂μ.prod μ) = (∫ x, f x ∂μ) * mass μ := by
  simpa [mass, integral_const] using
    (integral_prod_mul (μ := μ) (ν := μ) f (fun _ => (1:ℝ)))

theorem degree_sum (hw : BM W) :
    (∫ x, degree μ W x ∂μ) = pair μ W :=
  (integral_prod W hw.int).symm

theorem weighted_degree (hw : BM W) {f : α → ℝ} (hf : BM f) :
    (∫ a, W a * f a.1 ∂μ.prod μ) = ∫ x, degree μ W x * f x ∂μ := by
  rw [integral_prod _ (hw.mul (hf.comp measurable_fst)).int]
  simp_rw [integral_mul_const]
  rfl

theorem weighted_wedge (hw : BM W) :
    (∫ a, W a * degree μ W a.1 ∂μ.prod μ) = wedge μ W := by
  rw [weighted_degree μ hw (degree_bm μ hw)]
  simp only [wedge, pow_two]

theorem common_total (hw : BM W) (hs : ∀ x y, W (x,y) = W (y,x)) :
    (∫ a, common μ W a ∂μ.prod μ) = wedge μ W := by
  let F := fun z : (α × α) × α => W (z.1.1,z.2) * W (z.1.2,z.2)
  have hf : BM F :=
    (hw.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hw.comp (measurable_fst.snd.prodMk measurable_snd))
  change (∫ a, ∫ x, F (a,x) ∂μ ∂μ.prod μ) = _
  rw [← integral_prod F hf.int, integral_prod_symm F hf.int]
  apply integral_congr_ae
  filter_upwards with x
  have h : (∫ y, W (y,x) ∂μ) = degree μ W x := by
    apply integral_congr_ae
    filter_upwards with y
    exact hs y x
  have aux := integral_prod_mul (μ := μ) (ν := μ) (fun y => W (y,x)) (fun y => W (y,x))
  rw [h, ← pow_two] at aux
  exact aux

omit [IsFiniteMeasure μ] in
theorem degree_nonneg (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) (x : α) : 0 ≤ degree μ W x :=
  integral_nonneg (fun y => (hr (x,y)).1)

omit [IsFiniteMeasure μ] in
theorem common_nonneg (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) (a : α × α) :
    0 ≤ common μ W a :=
  integral_nonneg (fun y => mul_nonneg (hr (a.1,y)).1 (hr (a.2,y)).1)

theorem common_le (hw : BM W) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) (a : α × α) :
    common μ W a ≤ degree μ W a.1 := by
  have h₁ := hw.comp (measurable_prodMk_left (x := a.1))
  have h₂ := hw.comp (measurable_prodMk_left (x := a.2))
  apply integral_mono (h₁.mul h₂).int h₁.int
  intro y
  exact mul_le_of_le_one_right (hr (a.1,y)).1 (hr (a.2,y)).2

theorem common_lower (hw : BM W) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) (a : α × α) :
    degree μ W a.1 + degree μ W a.2 - mass μ ≤ common μ W a := by
  have h₁ := hw.comp (measurable_prodMk_left (x := a.1))
  have h₂ := hw.comp (measurable_prodMk_left (x := a.2))
  have h : (∫ z, W (a.1,z) + W (a.2,z) - 1 ∂μ) ≤ common μ W a := by
    apply integral_mono ((h₁.add h₂).sub (BM.const 1)).int (h₁.mul h₂).int
    intro z
    change W (a.1,z) + W (a.2,z) - 1 ≤ W (a.1,z) * W (a.2,z)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hr (a.1,z)).2)
      (sub_nonneg.mpr (hr (a.2,z)).2)]
  rw [integral_sub (h₁.add h₂).int (integrable_const _),
    integral_add h₁.int h₂.int, integral_const, smul_eq_mul, mul_one] at h
  exact h

private theorem common_avg {g : α × α → ℝ} (hg : BM g) (h0 : ∀ a, 0 ≤ g a)
    (hs : ∀ x y, g (x,y) = g (y,x))
    (hw : BM W) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) :
    2*(∫ a, g a * degree μ W a.1 ∂μ.prod μ) -
      (∫ a, g a ∂μ.prod μ)*mass μ ≤ ∫ a, g a * common μ W a ∂μ.prod μ := by
  have hl := hg.mul ((degree_bm μ hw).comp (measurable_fst (β := α)))
  have hu := hg.mul ((degree_bm μ hw).comp (measurable_snd (α := α)))
  have hswap : (∫ a, g a * degree μ W a.2 ∂μ.prod μ) =
      ∫ a, g a * degree μ W a.1 ∂μ.prod μ := by
    conv_rhs => rw [← integral_prod_swap]
    apply integral_congr_ae
    filter_upwards with a
    simp only [Prod.swap, hs a.1 a.2]
  have h : (∫ a, (g a * degree μ W a.1 + g a * degree μ W a.2) -
      g a * mass μ ∂μ.prod μ) ≤ ∫ a, g a * common μ W a ∂μ.prod μ := by
    apply integral_mono ((hl.add hu).int.sub (hg.int.mul_const _)) (hg.mul (common_bm μ hw)).int
    intro a
    change g a * degree μ W a.1 + g a * degree μ W a.2 - g a * mass μ ≤ g a * common μ W a
    simpa only [mul_sub, mul_add] using mul_le_mul_of_nonneg_left
      (common_lower μ hw hr a) (h0 a)
  rw [integral_sub (hl.add hu).int (hg.int.mul_const _),
    integral_add hl.int hu.int, integral_mul_const, hswap, ← two_mul] at h
  exact h

/-- Lens triangle estimates, valid also for a nonbinary bond. -/
theorem triangle_bounds (W : α × α → ℝ) (hmeas : Measurable W)
    (hs : ∀ x y, W (x,y) = W (y,x)) (hr : ∀ a, 0 ≤ W a ∧ W a ≤ 1) :
    2*wedge μ W - mass μ*pair μ W ≤ triangle μ W ∧
    triangle μ W ≤ mass μ^3 - 3*mass μ*pair μ W + 3*wedge μ W := by
  have hw := BM.bounded hmeas hr
  have h₁ := common_avg μ hw (fun a => (hr a).1) hs hw hr
  rw [weighted_wedge μ hw, mul_comm _ (mass μ)] at h₁
  refine ⟨h₁,?_⟩
  have h₂ := common_avg μ ((BM.const 1).sub hw) (fun a => sub_nonneg.mpr (hr a).2)
    (fun x y => congrArg (fun v => 1-v) (hs x y)) hw hr
  have hm := (common_bm μ hw).int (μ := μ.prod μ)
  have hd := ((degree_bm μ hw).comp (measurable_fst (β := α))).int (μ := μ.prod μ)
  have hc : (∫ _ : α × α, (1:ℝ) ∂μ.prod μ) = mass μ ^ 2 := by
    rw [first_moment μ (fun _ => (1:ℝ)), integral_const, smul_eq_mul, mul_one, pow_two]
    rfl
  simp only [sub_mul,one_mul,integral_sub hd (hw.mul ((degree_bm μ hw).comp measurable_fst)).int,
    integral_sub (integrable_const (1:ℝ)) hw.int,integral_sub hm (hw.mul (common_bm μ hw)).int,
    common_total μ hw hs,weighted_wedge μ hw,first_moment μ (degree μ W),degree_sum μ hw,hc] at h₂
  unfold triangle pair
  unfold pair at h₂
  linarith only [h₂]

end

end VirialSigns
