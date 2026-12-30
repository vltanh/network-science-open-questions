module

public import MayerRatios.CountSphere

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing
variable {q : ℕ → ℝ} {a s t c γ : ℝ} {L : ℕ}

/-- A bound for the pressure at higher activity when at least half the weight
remains on counts strictly below the target. -/
lemma cut (h : Weights q) (ha : 1 ≤ a) (ht : 0 < t) (hst : s ≤ t)
    (hprob : event q a t (Set.Iic 0) ≤ 1/2) :
    Real.log (grand q t) / a ≤ Real.log (grand q s) / a + (t - s) + 1 := by
  have ha' : 0 < a := by linarith
  let v := s/t
  have hv : 0 ≤ 1 - v := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have he := chernoff h ha' (A := (Set.Iic 0)ᶜ) (t := t) (c := v)
    (r := -tilt q a t v) (fun y hy => by
      have hpos : 0 < y := not_le.mp hy
      linarith only [mul_nonneg hv hpos.le])
  have hlo : 1/2 ≤ Real.exp (-a * -tilt q a t v) := by linarith only [he,hprob,h.compl a t (Set.Iic 0)]
  have hle := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/2)).mpr hlo
  rw [neg_mul_neg,tilt,show v*t=s by exact div_mul_cancel₀ _ ht.ne',
    sub_mul,one_mul,show v*t=s by exact div_mul_cancel₀ _ ht.ne',
    ← div_sub_div_same] at hle
  have hlog : (-1:ℝ) ≤ Real.log (1/2) := by
    rw [one_div,Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_left _ ha'
  linarith

lemma sized (hL : 0 < L) : 1 ≤ speed L := by
  have h : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : 1 ≤ closeDensity := Real.one_le_sqrt.mpr (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ h)

/-- A uniform surface estimate at t ≥ cL under the closed-tail condition. -/
lemma controlled {L : ℕ → ℕ} {t : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hp : Tendsto excess atTop (𝓝 γ)) (hc : 0 < c)
    (hprob : ∀ᶠ j in atTop, event (trials (L j)) (speed (L j)) (t j) (Set.Iic 0) ≤ 1/2) :
    ∃ K, ∀ᶠ j in atTop, c ≤ t j / (L j:ℝ) →
      Real.log (grand (trials (L j)) (t j)) / speed (L j) ≤
      t j - 3 * Real.log (L j) + K := by
  refine ⟨γ+1 + 7*(c+|γ+1|) - 3*Real.log c,?_⟩
  have hcast : Tendsto (fun j => (L j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hs := hcast.const_mul_atTop hc
  filter_upwards [hL.eventually (eventually_gt_atTop 0),hs.eventually (eventually_ge_atTop 1),
    (hp.comp hs).eventually (ge_mem_nhds (by linarith : γ < γ+1)),hprob]
    with j hj hjs hje hjp hr
  dsimp only [Function.comp_apply] at hje hjs
  have hl : (1:ℝ) ≤ L j := by exact_mod_cast hj
  have hl' : 0 < (L j:ℝ) := by positivity
  have hst := (le_div_iff₀ hl').mp hr
  have h₁ := cut (law (L j)) (sized hj) ((by positivity : 0 < c*L j).trans_le hst) hst hjp
  have h₂ := (Surface.excess_bounds (L j) hj (c*L j) γ hjs hje).2
  have h₃ : (γ+1) / L j ≤ |γ+1| :=
    (div_le_iff₀ hl').mpr ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hl))
  rw [Real.log_mul hc.ne' hl'.ne',mul_div_cancel_right₀ _ hl'.ne'] at h₂
  change Real.log (grand (trials (L j)) (c*L j)) / speed (L j) - _ + _ + _ ≤ _ at h₂
  linarith only [h₁,h₂,hje,h₃]

end
end MayerRatios.Counts
