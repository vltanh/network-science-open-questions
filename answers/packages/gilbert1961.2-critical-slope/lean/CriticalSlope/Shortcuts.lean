module

public import CriticalSlope.Entropy

public section

open Real

namespace CriticalSlope

open Topology Filter

/-- The deficit of the probability of at least one shortcut from
its mean lies between the quadratic and cubic Taylor bounds. -/
theorem deficit {u : ℝ} (hu : 0 ≤ u) :
    u^2/2-u^3/6 ≤ u - (1-exp (-u)) ∧ u - (1-exp (-u)) ≤ u^2/2 := by
  have upper (z : ℝ) (hz : 0 ≤ z) : z - (1-exp (-z)) ≤ z^2/2 := by
    rcases hz.eq_or_lt with h|h
    · simp [← h]
    let f := fun x : ℝ => x - (1-exp (-x)) - x^2/2
    have d : ∀ x, HasDerivAt f (1 - (0 - exp (-x)*(-1)) - (2*x)/2) x := by
      intro x
      have a := ((hasDerivAt_id' x).neg).exp
      have b := ((hasDerivAt_id' x).pow 2).div_const 2
      simpa [f, Pi.sub_def, Pi.add_def] using (((hasDerivAt_id' x).sub (a.const_sub 1)).sub b)
    have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
    obtain ⟨x,_,e⟩ := exists_hasDerivAt_eq_slope f _ h c.continuousOn (fun x _ => d x)
    have g := Real.add_one_le_exp (-x)
    have zz : (f z - f 0)/(z-0) ≤ 0 := by rw [← e]; linarith
    rw [div_le_iff₀ (by linarith)] at zz
    simp [f] at zz
    linarith
  refine ⟨?_,upper u hu⟩
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  let f := fun x : ℝ => x - (1-exp (-x)) - x^2/2 + x^3/6
  have d : ∀ x, HasDerivAt f
      (1 - (0 - exp (-x)*(-1)) - (2*x)/2 + (3*x^2)/6) x := by
    intro x
    have a := ((hasDerivAt_id' x).neg).exp
    have b := ((hasDerivAt_id' x).pow 2).div_const 2
    have c := ((hasDerivAt_id' x).pow 3).div_const 6
    simpa [f, Pi.sub_def, Pi.add_def] using ((((hasDerivAt_id' x).sub (a.const_sub 1)).sub b).add c)
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f _ h c.continuousOn (fun x _ => d x)
  have zz : 0 ≤ (f u - f 0)/(u-0) := by rw [← e]; linarith [upper x hx.1.le]
  rw [le_div_iff₀ (by linarith)] at zz
  simp [f] at zz
  linarith

/-- For a mixed Poisson branching equation, derive the finite positive
slope from its moment bounds and continuity at onset. -/
theorem shortcut_slope {σ d q C t : ℝ} {χ Q ρ : ℝ → ℝ} (hs : 0 < σ) (hd : 0 < d)
    (hq : 0 < q) (crit : σ * χ t = 1) (deriv : HasDerivAt χ d t)
    (mom : Tendsto Q (𝓝[>] 0) (𝓝 q)) (vanish : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (bounds : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < ρ h ∧
      σ^2 * Q h / 2 - C * ρ h ≤ (σ * χ (t+h) - 1) / ρ h ∧
      (σ * χ (t+h) - 1) / ρ h ≤ σ^2 * Q h / 2) :
    0 < 2*d/(σ*q) ∧ Tendsto (fun h => ρ h / h) (𝓝[>] 0) (𝓝 (2*d/(σ*q))) := by
  refine ⟨by positivity, ?_⟩
  have up := ((mom.const_mul (σ^2)).div_const 2)
  have lo := up.sub (vanish.const_mul C)
  rw [mul_zero, sub_zero] at lo
  have rat : Tendsto (fun h => (σ * χ (t+h) - 1) / ρ h) (𝓝[>] 0) (𝓝 (σ^2*q/2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
      (bounds.mono fun _ w => w.2.1) (bounds.mono fun _ w => w.2.2)
  have g := (deriv.tendsto_slope_zero_right.const_mul σ).div rat (by positivity)
  rw [show σ*d/(σ^2*q/2) = 2*d/(σ*q) by field_simp] at g
  apply g.congr'
  filter_upwards [bounds, rat.eventually (lt_mem_nhds (show 0 < σ^2*q/2 by positivity)),
    eventually_mem_nhdsWithin] with h hh e hp
  change 0 < (σ * χ (t+h) - 1) / ρ h at e
  have ne := (div_pos_iff_of_pos_right hh.1).mp e
  have hpos : 0 < h := hp
  dsimp
  rw [← mul_assoc, mul_comm σ, mul_assoc, mul_sub, crit]
  field_simp

end CriticalSlope
