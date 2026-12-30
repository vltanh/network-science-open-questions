module

public import MayerRatios.SmoothShellBasic

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology MeasureTheory Real
noncomputable section

namespace Smoothing

lemma height_top : Tendsto height atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma saturated {u : ℝ} (hu : 0 < u) :
    ∀ᶠ i in atTop, smoothTransition (height i * u) = 1 :=
  ((height_top.atTop_mul_const hu).eventually (eventually_ge_atTop 1)).mono
    fun _ h => smoothTransition.one_of_one_le h

/-- The potential diverges in each open component of the excluded region. -/
lemma diverges {b : ℝ} (hb : b ∈ Set.Icc (3:ℝ) 6) {x : Space 1}
    (hx : |x 0| < 3 ∨ b < |x 0| ∧ |x 0| < 6) :
    Tendsto (fun i => potential b i x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ height_top
  rcases hx with h|⟨h₁,h₂⟩
  · have hp : 0 < 9-(x 0)^2 := by nlinarith only [h,abs_nonneg (x 0),sq_abs (x 0)]
    filter_upwards [saturated hp] with i hi
    rw [potential,hi]
    exact le_mul_of_one_le_right (height_pos i).le
      (le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)))
  have hp : 0 < (x 0)^2-b^2 := by nlinarith only [h₁,hb.1,sq_abs (x 0)]
  have hq : 0 < 36-(x 0)^2 := by nlinarith only [h₂,abs_nonneg (x 0),sq_abs (x 0)]
  filter_upwards [saturated hp,saturated hq] with i hi hj
  rw [potential,hi,hj,mul_one]
  exact le_mul_of_one_le_right (height_pos i).le
    (le_add_of_nonneg_left (smoothTransition.nonneg _))

lemma pointwise {b : ℝ} (hb : b ∈ Set.Icc (3:ℝ) 6) {x : Space 1} (hx : |x 0| ≠ b) :
    Tendsto (fun i => interaction b i x) atTop (𝓝 (shell b x)) := by
  unfold shell
  split
  · rename_i h
    have hg : |x 0| < 3 ∨ b < |x 0| ∧ |x 0| < 6 :=
      h.imp_right fun q => ⟨lt_of_le_of_ne q.1 hx.symm,q.2⟩
    have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (diverges hb hg))
    simpa only [interaction,Function.comp_def,sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub he
  rename_i h
  simpa only [interaction,zero_off _ h,neg_zero,exp_zero,sub_self] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

lemma off_point (b : ℝ) : ∀ᵐ x : Space 1 ∂volume, x 0 ≠ b :=
  compl_mem_ae_iff.mpr
    (Measure.pi_hyperplane (α := fun _ : Fin 1 => ℝ) (fun _ => volume) 0 b)

lemma mass_limit {b : ℝ} (hb : b ∈ Set.Icc (3:ℝ) 6) :
    Tendsto (fun i => mass (interaction b i)) atTop (𝓝 (mass (shell b))) := by
  refine tendsto_integral_of_dominated_convergence (shell b)
    (fun i => (repulsive b i).integrable.aestronglyMeasurable) (gas_shell b).integrable
    (fun i => Eventually.of_forall fun x => ?_) ?_
  · rw [norm_of_nonneg ((repulsive b i).nonneg x)]
    exact dominated b i x
  filter_upwards [off_point b,off_point (-b)] with x hx hy
  apply pointwise hb
  intro he
  exact ((abs_eq ((abs_nonneg _).trans_eq he)).mp he).elim hx hy

end Smoothing

open Smoothing

/-- Approximate the hard interaction from below by smooth compactly supported potentials. -/
theorem shell_approximation (b : ℝ) (hb : b ∈ Set.Icc (3:ℝ) 6) :
    ∃ V : ℕ → Space 1 → ℝ,
      let g := fun i x => 1 - Real.exp (-V i x)
      (∀ i, (∀ n : ℕ, ContDiff ℝ n (V i)) ∧ HasCompactSupport (V i) ∧
        (∀ x, 0 ≤ V i x) ∧ (∀ x, V i (-x) = V i x) ∧ Repulsive (g i) ∧ g i ≤ shell b) ∧
      Tendsto (fun i => mass (g i)) atTop (𝓝 (mass (shell b))) := by
  exact ⟨potential b,fun i => ⟨smooth b i,compact b i,nonneg b i,even b i,repulsive b i,
    dominated b i⟩,mass_limit hb⟩

end
end MayerRatios.Jacobi
