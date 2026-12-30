module

public import MayerRatios.FrontCapCluster

@[expose] public section

namespace MayerRatios.Front.Cap

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

open Barrier

variable {F : ℂ → ℂ} {u H : ℝ} {b : ℕ → ℝ}

/-- Cauchy's estimate for the logarithm after removing the zeros of modulus at most 2u. -/
lemma log_bound (hu : 0 < u) (hH : 0 < H) (R : Removal F (2*u) H) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), R.G z = Complex.exp (g z)) ∧
      ∀ j : ℕ, ‖iteratedDeriv j g 0‖ ≤ (j.factorial:ℝ) * (6*H) / (3*u/2)^j := by
  have hr : 0 < 2*u := by positivity
  obtain ⟨g,hg,h₀,he⟩ := Zeros.log_ball R.regular R.value hr
    fun z hz => (R.bound z (mem_ball_zero_iff.mp hz)).1
  refine ⟨g, hg.analyticOnNhd isOpen_ball _ (mem_ball_self hr), h₀,
    eventually_of_mem (ball_mem_nhds _ hr) he, ?_⟩
  have hm : Set.MapsTo g (ball 0 (2*u)) {z : ℂ | z.re ≤ H} := by
    intro z hz
    have h := (R.bound z (mem_ball_zero_iff.mp hz)).2
    rw [he z hz, Complex.norm_exp, Real.exp_le_exp] at h
    exact h
  have hsub : closedBall (0:ℂ) (3*u/2) ⊆ ball 0 (2*u) := closedBall_subset_ball (by linarith)
  have hb (z : ℂ) (hz : z ∈ sphere (0:ℂ) (3*u/2)) : ‖g z‖ ≤ 6 * H := by
    have he' : ‖z‖ = 3*u/2 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hp := Complex.borelCaratheodory_zero hH hg hm hr (hsub (sphere_subset_closedBall hz)) h₀
    rw [he', show 2*u - 3*u/2 = u/2 by ring] at hp
    refine hp.trans_eq ?_
    field_simp
    ring
  exact fun j => Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by positivity) (hg.diffContOnCl_ball hsub) hb

lemma fact_ratio (n : ℕ) :
    (((n+2).factorial:ℝ) * (6*H) / (3*u/2)^(n+2)) / (n+1).factorial =
      (n+2:ℝ) * (6*H / (3*u/2)^(n+2)) := by
  rw [Nat.factorial_succ (n+1)]
  push_cast
  have h : (↑(n+1).factorial:ℝ) ≠ 0 := by positivity
  rw [div_right_comm]
  field_simp
  ring

lemma norm_left (b : ℕ → ℝ) (n : ℕ) :
    ‖(-1:ℂ)^(n+1) * (n+2:ℂ) * b (n+2)‖ = (n+2:ℝ) * |b (n+2)| := by
  have hn : ‖(n+2:ℂ)‖ = (n+2:ℝ) := by
    simpa using (Complex.norm_natCast (n+2))
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hn,
    Complex.norm_real, Real.norm_eq_abs]

lemma log_coefficient (hu : 0 < u) (hH : 0 < H) (R : Removal F (2*u) H)
    (hf : ∀ z, ‖z‖ < u → F z ≠ 0)
    (h₀ : b 0 = 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), Summable (fun n => (b n:ℂ)*z^n) ∧
      F z = Complex.exp (∑' n, (b n:ℂ)*z^n)) (n : ℕ) :
    |b (n+2)| ≤ 6*H / (3*u/2)^(n+2) + R.k / u^(n+2) := by
  obtain ⟨g,hg,hg₀,hg',hb⟩ := log_bound hu hH R
  have hp := Zeros.power_sums (Z := F) R.w hg hg₀ h₀ (by
    filter_upwards [hg',he] with z hz hz'
    exact ⟨(R.eqn z).trans (by rw [hz]),hz'⟩) n
  have hsum : ‖∑ i, R.w i ^ (n+2)‖ ≤ R.k / u^(n+2) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin R.k, (u⁻¹)^(n+2) := by
        exact sum_le_sum fun i _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (R.near hu hf i) _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  have herr : ‖(-1:ℂ)^n * iteratedDeriv (n+2) g 0 / ((n+1).factorial:ℂ)‖ ≤
      (n+2:ℝ) * (6*H / (3*u/2)^(n+2)) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
      ← fact_ratio n]
    exact div_le_div_of_nonneg_right (hb _) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+2:ℝ))
  have swap {x y z : ℂ} (h : x-y=z) : y=x-z := by rw [← h, sub_sub_cancel]
  rw [← norm_left, swap hp]
  refine (norm_sub_le _ _).trans ((add_le_add hsum herr).trans ?_)
  rw [mul_add, add_comm]
  exact add_le_add_right (le_mul_of_one_le_left (by positivity) (by linarith)) _

end
end MayerRatios.Front.Cap
