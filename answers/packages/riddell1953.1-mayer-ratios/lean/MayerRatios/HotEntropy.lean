module

public import MayerRatios.HotEntropyError

@[expose] public section

namespace MayerRatios.HotEntropy

open Filter Topology Packing
open scoped Classical
noncomputable section

variable {s x t γ E : ℝ}

def value (x s : ℝ) := (physicalPressure hardCore s - (x*closeDensity)*s) / closeDensity

lemma density_pos : 0 < closeDensity := by unfold closeDensity; positivity

lemma value_formula (x s : ℝ) : value x s = excess s + ((1-x)*s-3) - 3*Real.log s := by
  have hp := density_pos
  unfold value excess
  field_simp
  ring

lemma at_scale (hxt : (1-x)*t = 3) : value x t = excess t - 3*Real.log t := by
  rw [value_formula,hxt]
  ring

lemma at_half (hxt : (1-x)*t = 3) (ht : 0 < t) :
    value x (t/2) = excess (t/2) - 3*Real.log t + 3*(Real.log 2 - 1/2) := by
  rw [value_formula,Real.log_div ht.ne' (by norm_num)]
  linarith only [hxt]

lemma high_lower (hxt : (1-x)*t = 3) (ht : 0 < t) (hs : 0 < s) :
    excess s - 3*Real.log t ≤ value x s := by
  have h : (1-x)*s = 3*(s/t) := by rw [← hxt]; field_simp
  have hc := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [Real.log_div hs.ne' ht.ne'] at hc
  rw [value_formula,h]
  linarith

/-- A secant of nonpositive slope rules out a smaller value to its left. -/
lemma left (ht : 0 < t) (hs : s < t/2) (hle : value x t ≤ value x (t/2)) :
    value x (t/2) ≤ value x s := by
  have hc := (thermodynamic (by decide) sphereRepulsive).2.2
  have ha := hc.slope_mono_adjacent (Set.mem_univ s) (Set.mem_univ t) hs
    (by linarith : t/2 < t)
  unfold value at hle ⊢
  rw [div_le_div_iff_of_pos_right density_pos] at hle ⊢
  have hb : (physicalPressure hardCore t - physicalPressure hardCore (t/2))/(t-t/2) ≤
      x*closeDensity := by
    rw [div_le_iff₀ (by linarith : 0 < t-t/2)]
    linarith only [hle]
  have hz := (div_le_iff₀ (sub_pos.mpr hs)).mp (ha.trans hb)
  linarith only [hz]

lemma all_lower (ht : 0 < t) (hxt : (1-x)*t = 3)
    (he : ∀ s : ℝ, t/2 ≤ s → |excess s - γ| ≤ E)
    (he' : 2*E ≤ 3*(Real.log 2 - 1/2)) (s : ℝ) : γ - 3*Real.log t - E ≤ value x s := by
  have hhigh (u : ℝ) (hu : t/2 ≤ u) : γ - 3*Real.log t - E ≤ value x u :=
    le_trans (by linarith only [(abs_le.mp (he u hu)).1])
      (high_lower hxt ht (show 0 < u by linarith))
  by_cases hs : t/2 ≤ s
  · exact hhigh s hs
  have hle : value x t ≤ value x (t/2) := by
    rw [at_scale hxt,at_half hxt ht]
    linarith only [(abs_le.mp (he t (by linarith))).2,(abs_le.mp (he (t/2) le_rfl)).1,he']
  exact (hhigh _ le_rfl).trans (left ht (lt_of_not_ge hs) hle)

lemma bound (hx : x < 1)
    (he : ∀ s : ℝ, (3/(1-x))/2 ≤ s → |excess s - γ| ≤ E)
    (he' : 2*E ≤ 3*(Real.log 2 - 1/2)) :
    BddBelow {y | ∃ t : ℝ, y = physicalPressure hardCore t - (x*closeDensity)*t} ∧
    |entropyDual (physicalPressure hardCore) (x*closeDensity) / closeDensity -
      (3 * Real.log (1-x) + γ - 3*Real.log 3)| ≤ E := by
  let t := 3/(1-x)
  have hp : 0 < 1-x := sub_pos.mpr hx
  have ht : 0 < t := div_pos (by norm_num) hp
  have hxt : (1-x)*t = 3 := mul_div_cancel₀ _ hp.ne'
  have hcenter : 3*Real.log (1-x) + γ - 3*Real.log 3 = γ - 3*Real.log t := by
    unfold t
    rw [Real.log_div (by norm_num) hp.ne']
    ring
  let S := {y | ∃ s : ℝ, y = physicalPressure hardCore s - (x*closeDensity)*s}
  have htmem : physicalPressure hardCore t - (x*closeDensity)*t ∈ S := ⟨t,rfl⟩
  have hb : (γ - 3*Real.log t - E)*closeDensity ∈ lowerBounds S := by
    rintro _ ⟨s,rfl⟩
    exact (le_div_iff₀ density_pos).mp (all_lower ht hxt he he' s)
  have hB : BddBelow S := ⟨_,hb⟩
  have hlow : γ - 3*Real.log t - E ≤ sInf S / closeDensity :=
    (le_div_iff₀ density_pos).mpr (le_csInf ⟨_,htmem⟩ hb)
  have hup : sInf S / closeDensity ≤ value x t :=
    div_le_div_of_nonneg_right (csInf_le hB htmem) density_pos.le
  rw [at_scale hxt] at hup
  refine ⟨hB,?_⟩
  rw [hcenter]
  change |sInf S / closeDensity - (γ - 3*Real.log t)| ≤ E
  have hat := (abs_le.mp (he t (show t/2 ≤ t by linarith))).2
  exact abs_le.mpr ⟨by linarith only [hlow],by linarith only [hup,hat]⟩

end
end MayerRatios.HotEntropy

namespace MayerRatios

open Filter Topology Packing

/-- The dual entropy with the same error order as the pressure. -/
theorem entropyRate {A γ : ℝ} (hA : 0 < A)
    (hp : ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝[<] (1:ℝ),
      BddBelow {y | ∃ t : ℝ, y = physicalPressure hardCore t - (x*closeDensity)*t} ∧
      |entropyDual (physicalPressure hardCore) (x*closeDensity) / closeDensity -
        (3 * Real.log (1-x) + γ - 3*Real.log 3)| ≤ B * slopeError (3/(1-x)) ^ 2 := by
  refine ⟨4*A,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,HotEntropy.scale_limit.eventually
    (HotEntropy.uniform_error hA hp)] with x hx he
  exact HotEntropy.bound hx he.1 he.2

end MayerRatios
