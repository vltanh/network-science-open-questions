module

public import MayerRatios.ShellConvergence

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing Canonical

private lemma bulk_positive (hs : StrictConvexOn ℝ Set.univ p) (t : ℝ) : 0 < p t := by
  by_contra! h
  have h1 : 0 < p (t-1) := by
    have hi := hs.2 (Set.mem_univ (t-1)) (Set.mem_univ t) (by linarith)
      (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hi
    linarith [nonneg (1/2*(t-1) + 1/2*t)]
  obtain ⟨s,hst,he⟩ := (Eventually.and (eventually_lt_atBot (t-1))
    (Real.tendsto_exp_atBot.eventually (gt_mem_nhds h1))).exists
  have hu : p s < p (t-1) :=
    lt_of_le_of_lt ((thermodynamic (by decide) sphereRepulsive).2.1 s).2 he
  have hst' : 1 < t-s := by linarith
  have hst0 : 0 < t-s := by linarith
  have ha : 0 < 1/(t-s) := by positivity
  have hb : 0 < 1 - 1/(t-s) := sub_pos.mpr ((div_lt_one hst0).mpr hst')
  have hi := hs.2 (Set.mem_univ s) (Set.mem_univ t) (by linarith)
    ha hb (by ring)
  simp only [smul_eq_mul] at hi
  rw [show 1/(t-s)*s + (1-1/(t-s))*t = t-1 by field_simp; ring] at hi
  linarith [mul_lt_mul_of_pos_left hu ha, mul_lt_mul_of_pos_left (h.trans_lt h1) hb]

/-- At fixed positive excess volume the limiting sequence eventually has a volume derivative. -/
theorem canonicalVolumeDerivative {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q) {δ : ℝ} (hd : 0 < δ)
    (hw : ShellBounds N Q δ) {t : ℝ} (ht : supportsLine (physicalPressure hardCore) t (density δ)) :
    ∀ᶠ j in atTop, HasDerivAt
      (fun V : ℝ => Real.log (Q j (closeDensity / (N j:ℝ) * V - 1)))
      (pressureAt (N j) (Q j) δ) ((N j:ℝ) * (1+δ) / closeDensity) := by
  have htend := canonicalPressureLimit hp hs hc hd hw ht
  filter_upwards [htend.eventually (lt_mem_nhds (bulk_positive hs t))] with j hj
  have hn : (N j:ℝ) ≠ 0 := by
    intro hz
    simp [pressureAt,hz] at hj
  have hf : DifferentiableAt ℝ (Real.log ∘ Q j) δ := by
    apply differentiableAt_of_deriv_ne_zero
    intro hzero
    simp [pressureAt,hzero] at hj
  let x := (N j:ℝ) * (1+δ) / closeDensity
  let g := fun V : ℝ => closeDensity / (N j:ℝ) * V - 1
  have hg : HasDerivAt g (closeDensity / (N j:ℝ)) x := by
    simpa [g] using ((hasDerivAt_id' x).const_mul (closeDensity / (N j:ℝ))).sub_const 1
  have hx : g x = δ := by
    have hp' := close_pos.ne'
    unfold x g
    field_simp
    ring
  have hu : HasDerivAt (Real.log ∘ Q j) (deriv (Real.log ∘ Q j) δ) (g x) := by
    rw [hx]
    exact hf.hasDerivAt
  simpa only [g,x,Function.comp_def,pressureAt,mul_comm] using hu.comp x hg

end
end MayerRatios
