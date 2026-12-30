module

public import MayerRatios.FlowPoint
public import MayerRatios.Profile

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Variation.Extreme

variable {d : ℕ} {f : Space d → ℝ}

private lemma free_mass (hd : 0 < d) (hf : Repulsive f) {L : ℝ} (hL : 0 < L) :
    ∃ h : Space d → ℝ, Measurable h ∧ Integrable h volume ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1 - f x) ∧ (∀ x, h (-x) = h x) ∧ L ≤ mass h := by
  have hm : 0 < mass f := hf.pos
  let a := L + mass f + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left (add_pos hL hm).le
  let v : Space d := fun _ => a
  let B := Set.Icc (-v) v
  have hb : MeasurableSet B := measurableSet_Icc
  have hv : -v ≤ v := fun i => show -a ≤ a by linarith
  have hvol : L + mass f ≤ volume.real B := by
    have h : volume.real B = (a+a)^d := by
      simp [B,Measure.real,Real.volume_Icc_pi_toReal hv,v,sub_neg_eq_add]
    rw [h]
    refine le_trans ?_ (le_self_pow₀ (by linarith : 1 ≤ a+a) hd.ne')
    unfold a
    linarith
  have hi : IntegrableOn (fun _ => (1:ℝ)) B volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine ⟨B.indicator (fun x => 1 - f x), (measurable_const.sub hf.meas).indicator hb,
    (integrable_indicator_iff hb).mpr (hi.sub hf.integrable.integrableOn),?_,?_,?_⟩
  · intro x
    have h := sub_nonneg.mpr (hf.le_one x)
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact ⟨h,le_rfl⟩
    rw [Set.indicator_of_notMem hx]
    exact ⟨le_rfl,h⟩
  · intro x
    have hB : -x ∈ B ↔ x ∈ B := by
      simp only [B,Set.mem_Icc,neg_le_neg_iff]
      exact and_comm.trans (and_congr_left' neg_le)
    simp only [Set.indicator,hB,hf.even]
  · have h : (∫ x in B, f x) ≤ mass f :=
      setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
    rw [mass,integral_indicator hb,integral_sub hi hf.integrable.integrableOn,
      setIntegral_const,smul_eq_mul,mul_one]
    linarith

/-- A diffuse addition of prescribed mass inside a centred cube. -/
lemma addition (hd : 0 < d) (hf : Repulsive f) {H ε : ℝ} (hH : 0 < H) (he : 0 < ε) :
    ∃ g, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧ ∀ x, g x - f x ≤ ε := by
  obtain ⟨h,hm,hi,hb,hs,hl⟩ := free_mass hd hf (show 0 < H + H/ε by positivity)
  have hu : 0 < mass h := (show 0 < H + H/ε by positivity).trans_le hl
  let c := H / mass h
  have hc : 0 < c := div_pos hH hu
  have h₁ : c ≤ 1 := (div_le_one hu).mpr ((le_add_of_nonneg_right (by positivity)).trans hl)
  have h₂ : c ≤ ε := by
    rw [show c = H / mass h from rfl,div_le_iff₀ hu,mul_comm,← div_le_iff₀ he]
    exact (le_add_of_nonneg_left hH.le).trans hl
  let g := fun x => f x + c * h x
  have hfg : f ≤ g := fun x => le_add_of_nonneg_right (mul_nonneg hc.le (hb x).1)
  have ig : Integrable g volume := hf.integrable.add (hi.const_mul c)
  refine ⟨g,⟨hf.meas.add (measurable_const.mul hm),ig,fun x => (hf.nonneg x).trans (hfg x),
    ?_,?_,hf.pos.trans_le (integral_mono hf.integrable ig hfg)⟩, hfg,?_,?_⟩
  · intro x
    have hle := (mul_le_of_le_one_left (hb x).1 h₁).trans (hb x).2
    unfold g
    linarith
  · intro x
    simp only [g,hf.even,hs]
  · unfold g
    rw [mass,integral_add hf.integrable (hi.const_mul c),integral_const_mul]
    change mass f + H / mass h * mass h - mass f = H
    rw [div_mul_cancel₀ _ hu.ne',add_sub_cancel_left]
  · intro x
    change f x + c * h x - f x ≤ ε
    rw [add_sub_cancel_left]
    exact (mul_le_of_le_one_right hc.le ((hb x).2.trans
      (sub_le_self 1 (hf.nonneg x)))).trans h₂

lemma diffuse_sequence (hd : 0 < d) (hf : Repulsive f) {H : ℝ} (hH : 0 < H) :
    ∃ g : ℕ → Space d → ℝ, (∀ j, Repulsive (g j)) ∧ (∀ j, f ≤ g j) ∧
      (∀ j, mass (g j) - mass f = H) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, g j x - f x ≤ ε := by
  choose g hg hfg hm hb using fun j : ℕ =>
    addition hd hf hH (show 0 < 1/((j:ℝ)+1) by positivity)
  refine ⟨g,hg,hfg,hm,?_⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with j hj
  exact fun x => (hb j x).trans hj.le

end Variation.Extreme

/-- The infimum ranges over all repulsions above f with fixed extra mass. -/
theorem infimumRadius {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) :
    IsGLB {R | ∃ g, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧ R = radius g}
      (limitingRadius f H) := by
  constructor
  · rintro R ⟨g,hg,hle,hm,rfl⟩
    exact hm ▸ addedMass hd hf hg hle
  obtain ⟨g,hg,hle,hm,he⟩ := Variation.Extreme.diffuse_sequence hd hf hH
  intro b hb
  refine ge_of_tendsto (diffuseLimit hd hf hH g hg hle hm he) (.of_forall fun j => ?_)
  exact hb ⟨g j,hg j,hle j,hm j,rfl⟩

end
end MayerRatios
