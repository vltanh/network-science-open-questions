module

public import MayerRatios.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace MayerRatios.Zeros

open Filter Topology Metric

/-- Normalize a primitive of the logarithmic derivative at the centre. -/
private lemma log_ball {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    {R : ℝ} (hR : 0 < R) (hne : ∀ z ∈ ball (0:ℂ) R, G z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0:ℂ) R, G z = Complex.exp (g z) := by
  have hD : DifferentiableOn ℂ (fun z => deriv G z / G z) (ball 0 R) :=
    hG.deriv.differentiableOn.div hG.differentiableOn hne
  obtain ⟨g,hg₀,hg⟩ := hD.isExactOn_ball.with_val_at 0 0
  let H := fun z => G z * Complex.exp (-g z)
  have hd (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt H 0 z := by
    refine ((hG z).hasDerivAt.mul (hg z hz).neg.cexp).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [hne z hz]
    ring
  refine ⟨g,fun z hz => (hg z hz).differentiableAt.differentiableWithinAt,hg₀,?_⟩
  intro z hz
  have he : H z = H 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) R).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (mem_ball_self hR)
  simpa only [H,h₀,hg₀,neg_zero,Complex.exp_zero,one_mul,
    Complex.exp_neg,inv_one,mul_inv_eq_one₀ (Complex.exp_ne_zero _)] using he

/-- A logarithm on the inner disk and a Cauchy bound on its derivatives at zero. -/
theorem log_remainder {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    {V T : ℝ} (hV : 0 < V) (hT : 1 ≤ T)
    (h : ∀ z, ‖z‖ < 2 * T → G z ≠ 0 ∧ ‖G z‖ ≤ Real.exp (6 * V * T)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ (∀ᶠ z in 𝓝 (0:ℂ), G z = Complex.exp (g z)) ∧
      ∀ n : ℕ, ‖iteratedDeriv (n+2) g 0‖ ≤
        ((n+2).factorial:ℝ) * (12 * V / T^(n+1)) := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hr : 0 < 2*T := by positivity
  obtain ⟨g,hg,hg₀,he⟩ := log_ball hG h₀ hr fun z hz => (h z (mem_ball_zero_iff.mp hz)).1
  refine ⟨g,hg.analyticOnNhd isOpen_ball _ (mem_ball_self hr),hg₀,
    eventually_of_mem (ball_mem_nhds _ hr) he,?_⟩
  have hm : Set.MapsTo g (ball 0 (2*T)) {z : ℂ | z.re ≤ 6 * V * T} := by
    intro z hz
    have hu := (h z (mem_ball_zero_iff.mp hz)).2
    rw [he z hz,Complex.norm_exp,Real.exp_le_exp] at hu
    exact hu
  have hsub : closedBall (0:ℂ) T ⊆ ball 0 (2*T) := closedBall_subset_ball (by linarith)
  have hb (z : ℂ) (hz : z ∈ sphere (0:ℂ) T) : ‖g z‖ ≤ 12 * V * T := by
    have hz' : ‖z‖ = T := by simpa only [mem_sphere,dist_zero_right] using hz
    have hp := Complex.borelCaratheodory_zero (by positivity : 0 < 6 * V * T) hg hm hr
      (hsub (sphere_subset_closedBall hz)) hg₀
    rw [hz',show 2*T-T = T by ring] at hp
    refine hp.trans_eq ?_
    field_simp
    norm_num
  intro n
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n+2) ht
    (hg.diffContOnCl_ball hsub) hb).trans_eq ?_
  rw [pow_succ T (n+1)]
  field_simp

end MayerRatios.Zeros
