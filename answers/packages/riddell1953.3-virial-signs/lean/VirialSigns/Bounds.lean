module

public import VirialSigns.Defs

/-! Integration of bounded measurable observables on a finite lens. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace BM

variable {f g : α → ℝ}

theorem bounded (hf : Measurable f) (hr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : BM f :=
  ⟨hf, 1, fun x => by rw [Real.norm_of_nonneg (hr x).1]; exact (hr x).2⟩

theorem const (c : ℝ) : BM (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem int {μ : Measure α} [IsFiniteMeasure μ] (hf : BM f) : Integrable f μ := by
  obtain ⟨h,c,hc⟩ := hf
  exact Integrable.of_bound h.aestronglyMeasurable c (Filter.Eventually.of_forall hc)

theorem comp (hf : BM f) {v : β → α} (hv : Measurable v) : BM (fun x => f (v x)) := by
  obtain ⟨h,c,hc⟩ := hf
  exact ⟨h.comp hv,c,fun x => hc (v x)⟩

theorem mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨h,c,hc⟩ := hf
  obtain ⟨k,d,hd⟩ := hg
  refine ⟨h.mul k,c*d,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (hc x))

theorem add (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨h,c,hc⟩ := hf
  obtain ⟨k,d,hd⟩ := hg
  exact ⟨h.add k,c+d,fun x => (norm_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

theorem sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  obtain ⟨h,c,hc⟩ := hf
  obtain ⟨k,d,hd⟩ := hg
  exact ⟨h.sub k,c+d,fun x => (norm_sub_le _ _).trans (add_le_add (hc x) (hd x))⟩

theorem sq (hf : BM f) : BM (fun x => f x ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem integrate (μ : Measure β) [IsFiniteMeasure μ] {g : α → β → ℝ}
    (hg : BM (Function.uncurry g)) : BM (fun x => ∫ y, g x y ∂μ) := by
  obtain ⟨h,c,hc⟩ := hg
  refine ⟨h.stronglyMeasurable.integral_prod_right.measurable, c * μ.real Set.univ, fun x => ?_⟩
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun y => hc (x,y)))

/-- Completing the square with the weighted mean. -/
theorem weighted_square {μ : Measure α} [IsFiniteMeasure μ] (hf : BM f) (hg : BM g)
    (h0 : ∀ x, 0 ≤ f x) (h : 0 < ∫ x, f x ∂μ) :
    (∫ x, f x * g x ∂μ)^2 / (∫ x, f x ∂μ) ≤ ∫ x, f x * g x ^ 2 ∂μ := by
  let t := (∫ x, f x * g x ∂μ) / (∫ x, f x ∂μ)
  have hle : (∫ x, 2*t * (f x*g x) - t^2*f x ∂μ) ≤ (∫ x, f x * g x ^ 2 ∂μ) := by
    apply integral_mono (((hf.mul hg).int.const_mul _).sub (hf.int.const_mul _))
      (hf.mul hg.sq).int
    intro x
    change 2*t * (f x*g x) - t^2*f x ≤ f x * g x ^ 2
    nlinarith only [mul_nonneg (h0 x) (sq_nonneg (g x - t))]
  rw [integral_sub ((hf.mul hg).int.const_mul _) (hf.int.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  refine le_trans (le_of_eq ?_) hle
  dsimp [t]
  field_simp
  ring

end BM

variable (μ : Measure α) [IsFiniteMeasure μ] {W : α × α → ℝ}

theorem degree_bm (hw : BM W) : BM (degree μ W) :=
  BM.integrate (g := fun x y => W (x,y)) μ hw

theorem common_bm (hw : BM W) : BM (common μ W) :=
  BM.integrate (g := fun a : α × α => fun z => W (a.1,z) * W (a.2,z)) μ
    ((hw.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hw.comp (measurable_fst.snd.prodMk measurable_snd)))

theorem cross_bm (hw : BM W) : BM (Function.uncurry (cross W)) :=
  ((hw.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hw.comp (measurable_fst.snd.prodMk measurable_snd.fst))).mul
    ((hw.comp (measurable_fst.fst.prodMk measurable_snd.snd)).mul
      (hw.comp (measurable_fst.snd.prodMk measurable_snd.snd)))

end

end VirialSigns
