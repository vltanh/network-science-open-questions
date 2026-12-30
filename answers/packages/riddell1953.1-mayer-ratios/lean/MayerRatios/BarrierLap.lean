module

public import MayerRatios.BarrierLapSeries

@[expose] public section

namespace MayerRatios.Barrier

open Filter MeasureTheory MayerRatios.Barrier.Interval
open scoped Classical
noncomputable section

variable {h p : ℝ}

lemma nearest_barrier (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    Nearest (barrier h p) := by
  have h₁ := (ShiftRoot.rods_law (a := 1) (by norm_num)).1
  have h₂ := (ShiftRoot.rods_law (a := 2) (by norm_num)).1
  have hm : Measurable (barrier h p) := by
    have ht : Measurable (fun x : Space 1 => |x 0|) :=
      continuous_abs.measurable.comp (measurable_pi_apply _)
    exact Measurable.ite (measurableSet_lt ht measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt ht measurable_const) measurable_const measurable_const)
  have hl (x : Space 1) : ShiftRoot.rods 1 x ≤ barrier h p x := by
    unfold ShiftRoot.rods barrier
    split_ifs <;> linarith
  have hu (x : Space 1) : barrier h p x ≤ ShiftRoot.rods 2 x := by
    unfold ShiftRoot.rods barrier
    split_ifs <;> linarith
  have hn (x : Space 1) := (h₁.nonneg x).trans (hl x)
  have hi := h₂.integrable.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa only [Real.norm_of_nonneg (hn x)] using hu x)
  refine nearest_of_core ⟨hm,hi,hn,fun x => (hu x).trans (h₂.le_one x),
    fun x => by simp [barrier],h₁.pos.trans_le (integral_mono h₁.integrable hi hl)⟩
    zero_lt_one (fun _ hx => ite_eq_left hx) ?_
  intro x hx
  rw [barrier,ite_eq_right (by linarith),ite_eq_right (by linarith)]

/-- Split the weighted exponential at the edges of the barrier. -/
lemma square_gap (hh : 0 < h) (p : ℝ) (s : ℂ) :
    gap (barrier h p) s true =
      fun y => (p:ℂ)*tailExp s 1 y + (1-(p:ℂ))*tailExp s (1+h) y := by
  funext y
  simp only [gap,tail_value]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy,gate,ite_eq_left rfl,barrier,abs_of_nonneg hy]
    by_cases h₁ : 1 ≤ y
    · rw [ite_eq_left h₁,ite_eq_right (not_lt.mpr h₁)]
      by_cases h₂ : 1+h ≤ y
      · rw [ite_eq_left h₂,ite_eq_right (not_lt.mpr h₂),sub_zero,Complex.ofReal_one]
        ring
      rw [ite_eq_right h₂,ite_eq_left (lt_of_not_ge h₂),sub_sub_cancel,mul_zero,add_zero,
        mul_comm]
    rw [ite_eq_left (lt_of_not_ge h₁),ite_eq_right h₁,ite_eq_right (show ¬1+h ≤ y by linarith),
      sub_self,Complex.ofReal_zero,mul_zero,mul_zero,mul_zero,add_zero]
  rw [ite_eq_right hy,ite_eq_right (show ¬1 ≤ y by linarith),
    ite_eq_right (show ¬1+h ≤ y by linarith),zero_mul,mul_zero,mul_zero,add_zero]

lemma square_transform (hh : 0 < h) (p : ℝ) {s : ℂ} (hs : 0 < s.re) :
    omegaGap (barrier h p) s = B h p s / s := by
  rw [omegaGap,square_gap hh,integral_add ((tail_integrable hs _).const_mul _)
    ((tail_integrable hs _).const_mul _),integral_const_mul,integral_const_mul,
    tail_integral hs,tail_integral hs,Complex.ofReal_one,mul_one,Complex.ofReal_add,
    Complex.ofReal_one,B,show -s*(1+(h:ℂ)) = -(1+(h:ℂ))*s by ring]
  ring

/-- Laplace transform from the interval partition integral. -/
theorem barrierLaplace {h p : ℝ} (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    Repulsive (barrier h p) ∧ Laplace h p := by
  have hf := nearest_barrier hw hp hp'
  refine ⟨hf.toRepulsive,fun z => ⟨continuous_partition hf.toRepulsive z,fun s hs =>
    ⟨integrable_partition hf.toRepulsive hs,?_⟩⟩⟩
  have hs' := lt_of_le_of_lt (norm_nonneg z) hs
  have hn : s ≠ 0 := fun he => by simp [he] at hs'
  have he : s^2 * (1 - z*(B h p s/s)) = s * H h p z s := by
    unfold H
    field_simp
  change (∫ L in Set.Ici 0, damped (barrier h p) s z L) = _
  rw [partition_laplace hf hs,square_transform hh p hs',← he,div_eq_mul_inv z,mul_inv]
  ring

end
end MayerRatios.Barrier
