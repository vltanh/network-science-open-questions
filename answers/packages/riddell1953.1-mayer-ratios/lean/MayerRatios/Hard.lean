module

public import MayerRatios.HardFill
public import MayerRatios.HardSplit
public import MayerRatios.EnergyCriterion

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

namespace Exclusion

variable {d : ℕ}

lemma box (i : Fin d) {L : ℝ} (hL : 0 < L) :
    ∃ (b : Space d → ℝ) (R : ℝ), Repulsive b ∧ (∀ x, b x = 0 ∨ b x = 1) ∧
      0 < R ∧ (∀ x : Space d, R < |x i| → b x = 0) ∧ L ≤ mass b := by
  let a := L + 1
  let v : Space d := fun _ => a
  let B := Set.Icc (-v) v
  let b := B.indicator (fun _ => (1:ℝ))
  have ha : 1 ≤ a := le_add_of_nonneg_left hL.le
  have hv : -v ≤ v := fun i => show -a ≤ a by linarith
  have hvol : L ≤ mass b := by
    have hb : volume.real B = (a+a)^d := by
      simp [B,Measure.real,Real.volume_Icc_pi_toReal hv,v,sub_neg_eq_add]
    rw [mass,show b = B.indicator _ from rfl,integral_indicator measurableSet_Icc,
      setIntegral_const,smul_eq_mul,mul_one,hb]
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    refine le_trans ?_ (le_self_pow₀ (by linarith : 1 ≤ a+a) hd.ne')
    unfold a
    linarith
  have he (x) : b x = 0 ∨ b x = 1 := by
    unfold b
    by_cases h : x ∈ B <;> simp [Set.indicator,h]
  refine ⟨b,a,⟨measurable_const.indicator measurableSet_Icc,?_,?_,?_,?_,hL.trans_le hvol⟩,he,
    zero_lt_one.trans_le ha,?_,hvol⟩
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top)
  · intro x
    rcases he x with e|e <;> simp [e]
  · intro x
    rcases he x with e|e <;> simp [e]
  · intro x
    have hB : -x ∈ B ↔ x ∈ B := by
      simp only [B,Set.mem_Icc,neg_le_neg_iff]
      exact and_comm.trans (and_congr_left' neg_le)
    by_cases hx : x ∈ B <;> simp [b,hB,hx]
  intro x hx
  exact Set.indicator_of_notMem
    (fun h : x ∈ B => hx.not_ge (abs_le.mpr ⟨h.1 i,h.2 i⟩)) _

lemma split_n (i : Fin d) {L : ℝ} (hL : 0 < L) :
    ∃ E : ℝ, ∀ n : ℕ, ∃ (b : Space d → ℝ) (R : ℝ), Repulsive b ∧
      (∀ x, b x = 0 ∨ b x = 1) ∧ 0 < R ∧ (∀ x : Space d, R < |x i| → b x = 0) ∧
      L ≤ mass b ∧ energy b = (3/4)^n * E := by
  obtain ⟨b,R,hb,he,hR,hr,hm⟩ := box i hL
  refine ⟨energy b,fun n => ?_⟩
  induction n with
  | zero => exact ⟨b,R,hb,he,hR,hr,hm,by simp⟩
  | succ n ih =>
    obtain ⟨c,r,hc,hc',h₀,h₁,h₂,h₃⟩ := ih
    obtain ⟨u,hu,hu',h₄,h₅,h₆⟩ := splitExclusion i hc hc' h₀ h₁
    refine ⟨u,5*r,hu,hu',by positivity,h₄,h₂.trans_eq h₅.symm,?_⟩
    rw [h₆,h₃,pow_succ]
    ring

end Exclusion

/-- The infimum is unchanged when adding only hard exclusions. -/
theorem hardInfimum {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) :
    IsGLB {R | ∃ g, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧
      (∀ x, g x = f x ∨ g x = 1) ∧ R = radius g} (limitingRadius f H) := by
  constructor
  · rintro R ⟨g,hg,hle,hm,_,rfl⟩
    exact hm ▸ addedMass hd hf hg hle
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨E,hE⟩ := Exclusion.split_n i (add_pos (show 0 < mass f from hf.pos) hH)
  have he (n : ℕ) : ∃ g, Repulsive g ∧ f ≤ g ∧ mass g - mass f = H ∧
      (∀ x, g x = f x ∨ g x = 1) ∧ energy (g-f) ≤ (3/4)^n * E := by
    obtain ⟨b,R,hb,he,hR,hr,hm,he'⟩ := hE n
    rw [← he']
    exact fillExclusion i hf hb he hR hr hH hm
  choose g hg hle hm hu hb using he
  have ht : Tendsto (fun j => energy (g j - f)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_const E
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun j => (energyPos (added_repulsive hf (hg j) (hle j) hH (hm j)).1).le) hb
  intro b hl
  refine ge_of_tendsto ((energyCriterion hd hf hH g hg hle hm).mpr ht) (.of_forall fun j => ?_)
  exact hl ⟨g j,hg j,hle j,hm j,hu j,rfl⟩

end
end MayerRatios
