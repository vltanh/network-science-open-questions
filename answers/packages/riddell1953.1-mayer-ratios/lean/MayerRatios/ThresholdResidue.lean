module

public import MayerRatios.ThresholdResidueLimit

@[expose] public section

namespace MayerRatios.Threshold.Residue

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a z P M : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ}

private lemma phase_start (hg : Transform a G) (hp : Pole G z P M) (hc : Arc a G u D)
    (hs : u 0 < M) :
    Tendsto (fun y => phase G z P (path u y)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hπ := div_pos Real.pi_pos hg.pos
  have hu := ((hc.cont 0 ⟨le_rfl,hπ⟩).mono Set.Ioo_subset_Ico_self).tendsto
  rw [nhdsWithin_Ioo_eq_nhdsGT hπ] at hu
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp₀ : Tendsto (path u) (𝓝[>] (0:ℝ)) (𝓝 (u 0:ℂ)) := by
    unfold path
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      hu.ofReal.add (hy.ofReal.mul_const Complex.I)
  have hpos := add_pos hc.start hp.pressure
  have hsl : (u 0:ℂ) + P ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hpos))
  have h := (phase_cont hg hp (by simpa using hs) hsl).tendsto.comp hp₀
  have he : phase G z P (u 0) = 0 := by
    rw [phase,← Complex.ofReal_add,Complex.arg_ofReal_of_nonneg hpos.le]
    simp [vertical]
  rw [he] at h
  exact h

private lemma phase_on_arc (hg : Transform a G) (hp : Pole G z P M) (hc : Arc a G u D)
    (y : ℝ) (hy : y ∈ Set.Ioo 0 (Real.pi/a)) (hs : u y + y < M) :
    HasDerivAt (fun t => phase G z P (path u t)) (D y / (1+z*D y)) y := by
  have hpath : HasDerivAt (path u) (((deriv u y:ℝ):ℂ) + Complex.I) y := by
    unfold path
    simpa only [Complex.ofReal_one,one_mul] using
      (hc.diff y hy).hasDerivAt.ofReal_comp.fun_add
        ((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I)
  have hsl : path u y + P ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inr (by simpa using hy.1.ne'))
  have hne : path u y ≠ 0 :=
    fun he => hy.1.ne' (by simpa using congrArg Complex.im he)
  have hh : G (path u y) = D y * path u y := hc.eqn y (Set.Ioo_subset_Ico_self hy)
  have hq : G (path u y) / denominator G z (path u y) = ↑(D y / (1+z*D y)) := by
    rw [denominator,hh,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_mul,show path u y + z * (D y * path u y) =
        (1+(z:ℂ)*D y) * path u y by ring,mul_div_mul_right _ _ hne]
  have h := phase_deriv hg hp hpath (by simpa [abs_of_pos hy.1] using hs) hsl
  rw [hq] at h
  simpa [-Complex.ofReal_div] using h

private lemma arc_integrable (hc : Arc a G u D) (hπ : 0 < Real.pi/a) (hz : 0 < z) :
    IntervalIntegrable (fun y => D y / (1+z*D y)) volume 0 (Real.pi/a) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hπ.le]
  refine hc.contD.div (continuousOn_const.add (continuousOn_const.mul hc.contD)) ?_
  intro y hy
  have hd : 0 ≤ D y := by
    rw [← hc.last]
    exact hc.anti.antitoneOn hy ⟨hπ.le,le_rfl⟩ hy.2
  exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hz.le hd)).ne'

end
end MayerRatios.Threshold.Residue

namespace MayerRatios.Threshold

open Filter Topology MeasureTheory Residue

/-- Integrating the pressure derivative along the curve extracts the physical residue. -/
theorem residueFormula {a : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ} (hg : Transform a G)
    (hc : Arc a G u D) :
    ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), ∀ P : ℝ, 0 < P → (P:ℂ) = z * G (-P) →
      (∫ y in Set.Icc 0 (Real.pi / a), D y / (1 + z*D y)) =
        Real.pi * (G (-P) / (1 + (z:ℂ)*deriv G (-P))).re := by
  obtain ⟨M,hM⟩ := hc.upper
  have hπ := div_pos Real.pi_pos hg.pos
  have h₀ := hM 0 ⟨le_rfl,hπ⟩
  have hpM := add_pos (hc.start.trans h₀) hπ
  filter_upwards [eventual_pole hg hpM] with z hz
  intro P hP he
  have hp := hz P hP he
  have hstart := phase_start hg hp hc (h₀.trans (lt_add_of_pos_right M hπ))
  have hder : ∀ y ∈ Set.Ioo 0 (Real.pi/a), HasDerivAt
      (fun t => phase G z P (path u t)) (D y / (1 + z*D y)) y :=
    fun y hy => phase_on_arc hg hp hc y hy
      (add_lt_add (hM y (Set.Ioo_subset_Ico_self hy)) hy.2)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hπ.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hπ hder
      (arc_integrable hc hπ hp.pos) hstart (phase_limit hg hp hc),sub_zero]
  rfl

end MayerRatios.Threshold
