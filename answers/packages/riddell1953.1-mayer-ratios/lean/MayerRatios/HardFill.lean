module

public import MayerRatios.CycleMixed

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Filling

variable {d : ℕ} {f b : Space d → ℝ}

def portion (i : Fin d) (f b : Space d → ℝ) (L : ℝ) (x : Space d) :=
  if |x i| ≤ L then b x * (1-f x) else 0

lemma portion_meas (i : Fin d) (hf : Repulsive f) (hb : Repulsive b) (L : ℝ) :
    Measurable (portion i f b L) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
    (measurable_pi_apply i)) measurable_const) (hb.meas.mul (measurable_const.sub hf.meas))
    measurable_const

lemma portion_range (i : Fin d) (hf : Repulsive f) (hb : Repulsive b) (L : ℝ) (x : Space d) :
    0 ≤ portion i f b L x ∧ portion i f b L x ≤ b x := by
  unfold portion
  split
  · exact ⟨mul_nonneg (hb.nonneg _) (sub_nonneg.mpr (hf.le_one _)),
      mul_le_of_le_one_right (hb.nonneg _) (sub_le_self _ (hf.nonneg _))⟩
  exact ⟨le_rfl,hb.nonneg _⟩

lemma portion_int (i : Fin d) (hf : Repulsive f) (hb : Repulsive b) (L : ℝ) :
    Integrable (portion i f b L) volume :=
  hb.integrable.mono_nonneg (portion_meas i hf hb L).aestronglyMeasurable
    (.of_forall fun x => (portion_range i hf hb L x).1)
    (.of_forall fun x => (portion_range i hf hb L x).2)

private lemma off_plane (i : Fin d) (L : ℝ) : ∀ᵐ x : Space d ∂volume, x i ≠ L :=
  compl_mem_ae_iff.mpr
    (Measure.pi_hyperplane (α := fun _ : Fin d => ℝ) (fun _ => volume) i L)

/-- The slab mass varies continuously because its boundary has measure zero. -/
lemma continuous_mass (i : Fin d) (hf : Repulsive f) (hb : Repulsive b) :
    Continuous (fun L => mass (portion i f b L)) := by
  apply continuous_iff_continuousAt.mpr
  intro L
  refine continuousAt_of_dominated (F := portion i f b)
    (.of_forall fun s => (portion_meas i hf hb s).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun x => ?_) hb.integrable ?_
  · obtain ⟨hp,hq⟩ := portion_range i hf hb s x
    exact (Real.norm_of_nonneg hp).le.trans hq
  filter_upwards [off_plane i L,off_plane i (-L)] with x hp hn
  have hne : |x i| ≠ L := by
    intro he
    exact ((abs_eq ((abs_nonneg _).trans_eq he)).mp he).elim hp hn
  rcases hne.lt_or_gt with hl|hl
  · refine (continuousAt_const (y := b x * (1-f x))).congr ?_
    filter_upwards [eventually_gt_nhds hl] with s hs
    exact (ite_eq_left hs.le).symm
  refine (continuousAt_const (y := (0:ℝ))).congr ?_
  filter_upwards [eventually_lt_nhds hl] with s hs
  exact (ite_eq_right (not_le.mpr hs)).symm

lemma choose_mass (i : Fin d) (hf : Repulsive f) (hb : Repulsive b)
    {R : ℝ} (hR : 0 < R) (hr : ∀ x : Space d, R < |x i| → b x = 0)
    {H : ℝ} (hH : 0 < H) (hm : mass f + H ≤ mass b) :
    ∃ L ∈ Set.Icc 0 R, mass (portion i f b L) = H := by
  have h₀ : mass (portion i f b 0) = 0 := by
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
    filter_upwards [off_plane i 0] with x hx
    exact ite_eq_right (not_le.mpr (abs_pos.mpr hx))
  have h₁ : mass b - mass f ≤ mass (portion i f b R) := by
    unfold mass
    rw [← integral_sub hb.integrable hf.integrable]
    refine integral_mono (hb.integrable.sub hf.integrable) (portion_int i hf hb R) fun x => ?_
    change b x - f x ≤ portion i f b R x
    unfold portion
    split
    · rw [mul_sub,mul_one]
      exact sub_le_sub_left (mul_le_of_le_one_left (hf.nonneg _) (hb.le_one _)) _
    · rename_i hx
      rw [hr x (not_le.mp hx)]
      exact sub_nonpos.mpr (hf.nonneg x)
  exact intermediate_value_Icc hR.le (continuous_mass i hf hb).continuousOn
    (show H ∈ Set.Icc _ _ from ⟨h₀.trans_le hH.le,(le_sub_iff_add_le'.mpr hm).trans h₁⟩)

private lemma product_int (hf : Repulsive f) (x : Space d) :
    Integrable (fun y => f y * f (y+x)) volume := by
  refine hf.integrable.mul_bdd (c := 1) (hf.meas.comp
    (measurable_id.add_const x)).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (hf.nonneg _)]
  exact hf.le_one _

lemma energy_mono (hf : Repulsive f) (hb : Repulsive b) (hle : f ≤ b) :
    energy f ≤ energy b := by
  refine integral_mono (CycleMixed.overlap_square hf hf).1
    (CycleMixed.overlap_square hb hb).1 fun x => ?_
  refine pow_le_pow_left₀ (CycleMixed.overlap_nonneg hf hf x) ?_ 2
  exact integral_mono (product_int hf x) (product_int hb x) fun y =>
    mul_le_mul (hle y) (hle (y+x)) (hf.nonneg _) (hb.nonneg _)

end Filling

open Filling

/-- Filling an interaction to one inside an exclusion of sufficient volume. -/
theorem fillExclusion {d : ℕ} (i : Fin d) {f b : Space d → ℝ}
    (hf : Repulsive f) (hb : Repulsive b) (he : ∀ x, b x = 0 ∨ b x = 1)
    {R : ℝ} (hR : 0 < R) (hr : ∀ x : Space d, R < |x i| → b x = 0)
    {H : ℝ} (hH : 0 < H) (hm : mass f + H ≤ mass b) :
    ∃ g : Space d → ℝ, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧
      (∀ x, g x = f x ∨ g x = 1) ∧ energy (g-f) ≤ energy b := by
  obtain ⟨L,_,hL⟩ := choose_mass i hf hb hR hr hH hm
  let h := portion i f b L
  have hle : h ≤ b := fun x => (portion_range i hf hb L x).2
  have hh : Repulsive h := by
    refine ⟨portion_meas i hf hb L,portion_int i hf hb L,
      fun x => (portion_range i hf hb L x).1, fun x => (hle x).trans (hb.le_one _),
      ?_,hH.trans_eq hL.symm⟩
    intro x
    simp only [h,portion,Pi.neg_apply,abs_neg,hf.even,hb.even]
  have hfg : f ≤ f + h := fun x => le_add_of_nonneg_right (hh.nonneg x)
  have hi := hf.integrable.add hh.integrable
  have hp (x) : (f+h) x = f x ∨ (f+h) x = 1 := by
    rcases he x with hx|hx <;> by_cases hs : |x i| ≤ L <;> simp [h,portion,hx,hs]
  refine ⟨f+h,⟨hf.meas.add hh.meas,hi,fun x => (hf.nonneg x).trans (hfg x),?_,?_,
    hf.pos.trans_le (integral_mono hf.integrable hi hfg)⟩,hfg,?_,hp,?_⟩
  · intro x
    exact (hp x).elim (fun hx => hx.trans_le (hf.le_one x)) (fun hx => hx.le)
  · intro x
    rw [Pi.add_apply,Pi.add_apply,hf.even,hh.even]
  · change (∫ x, f x + h x) - mass f = H
    rw [integral_add hf.integrable hh.integrable,mass,add_sub_cancel_left]
    exact hL
  · rw [add_sub_cancel_left]
    exact energy_mono hh hb hle

end
end MayerRatios
