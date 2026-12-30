module

public import MayerRatios.WallChoice

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing Counts

/-- In free cubes the pressure asymptotic in the bulk implies an exact criterion
for the deficit large deviation principle. -/
theorem sphereThreshold {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Counts.largeDeviations (fun j => gasCoeff hardCore (Counts.freeCube (L j)))
        (fun j => Counts.speed (L j)) t ↔
      Tendsto (fun j => t j / L j) atTop (𝓝 0) := by
  refine ⟨fun h => ?_,sphereDeviations hp hL ht⟩
  have hz (b : ℝ) : ∀ᶠ j in atTop,
      event (trials (L j)) (speed (L j)) (t j) (Set.Iic 0) ≤ Real.exp (-speed (L j) * b) :=
    h.1 _ isClosed_Iic b (fun _ hx hp => (hp.not_ge hx).elim)
  have hh : ∀ᶠ j in atTop,
      event (trials (L j)) (speed (L j)) (t j) (Set.Iic 0) ≤ 1/2 := by
    filter_upwards [hz 1,hL.eventually (eventually_ge_atTop 1)] with j hj hl
    refine hj.trans ?_
    rw [mul_one,Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith only [sized hl,Real.add_one_le_exp (speed (L j))]
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun c hc => ?_⟩
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),hL.eventually (eventually_gt_atTop 0)] with j hj hl
    exact hx.trans_le (div_nonneg hj.le (by positivity))
  obtain ⟨K,hK⟩ := controlled hL hp hc hh
  let b := |allowanceWall K| + 4
  obtain ⟨u,hu,hu',hcost⟩ := small (by unfold b; positivity : 0 ≤ b+3)
  have hb : allowanceWall K + 3 < b := by unfold b; linarith [le_abs_self (allowanceWall K)]
  have htail : ∀ y ∈ Set.Iic u, 0 < y → b < cost y := by
    intro y hle hy
    have hlog := Real.log_le_log (show 0 < y/3 by positivity)
      (div_le_div_of_nonneg_right hle (by norm_num))
    unfold cost at hcost ⊢
    linarith
  filter_upwards [hL.eventually (eventually_ge_atTop 1),ht.eventually (eventually_gt_atTop 0),
    hK,h.1 _ isClosed_Iic b htail,hz (upperCost K u)] with j hl ht' he h₁ h₂
  exact lt_of_not_ge fun hx => trial_conflict hl ht' (he hx) hu hu' hb h₁ h₂

end
end MayerRatios
