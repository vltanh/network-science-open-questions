module

public import HashimotoEdge.Series

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

private theorem denAnalytic (I : Finset ℕ) (b : ℕ → ℂ) (h : ℕ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (den I b h) z := by
  unfold den
  refine I.analyticAt_fun_prod fun i _ => ?_
  exact (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).fun_pow _

private theorem numAnalytic (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (num I a b h) z := by
  unfold num
  refine I.analyticAt_fun_sum fun i _ => ?_
  exact analyticAt_const.fun_mul (denAnalytic _ _ _ _)

/-- Clearing denominators continues the generating function across the disk. See `lem:clear`. -/
theorem clearing (s : ℝ) (g : ℕ → ℂ) (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ)
    (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (U : Set ℂ) (F : ℂ → ℂ)
    (hs : 0 < s) (hc : 0 ≤ C) (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n)
    (hg : ∀ n, g n = e n + ∑ i ∈ I, term (a i) (b i) (h i) n)
    (h₀ : 0 ∈ U) (hu : IsPreconnected U) (hl : U ⊆ Metric.ball 0 (1/s))
    (ha : AnalyticOnNhd ℂ F U) (hf : ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => g n * z^n) (F z)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ U, den I b h z * F z = H z := by
  obtain ⟨E,hE,hS⟩ := errorSeries s e C p hs hc he
  let H : ℂ → ℂ := fun z => den I b h z * E z + num I a b h z
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 (1/s)) := fun z hz =>
    ((denAnalytic I b h z).fun_mul (hE z hz)).fun_add (numAnalytic I a b h z)
  have hG : AnalyticOnNhd ℂ (fun z => den I b h z * F z) U :=
    fun z hz => (denAnalytic I b h z).fun_mul (ha z hz)
  refine ⟨H,hH,?_⟩
  suffices Set.EqOn (fun z => den I b h z * F z) H U from fun _ hz => this hz
  refine hG.eqOn_of_preconnected_of_eventuallyEq (hH.mono hl) hu h₀ ?_
  have hsmall : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ I, ‖b i * z‖ < 1 := by
    refine (eventually_all_finset I).mpr fun i _ => ?_
    have hi : Continuous (fun z : ℂ => ‖b i * z‖) := by fun_prop
    exact (hi.tendsto 0).eventually_lt_const (by simp)
  filter_upwards [hsmall, hf, Metric.ball_mem_nhds (0:ℂ) (show 0 < 1/s by positivity)]
    with z hz hs' hb
  have hT := hasSum_sum (s := I)
    (f := fun i n => term (a i) (b i) (h i) n * z^n)
    (a := fun i => a i / (1-b i*z)^(h i+1))
    (fun i hi => termSeries _ _ _ _ (hz i hi))
  have hsum : F z = E z + ∑ i ∈ I, a i / (1-b i*z)^(h i+1) := by
    refine hs'.unique (((hS z hb).add hT).congr_fun fun n => ?_)
    rw [hg, add_mul, Finset.sum_mul]
  change den I b h z * F z = den I b h z * E z + ∑ i ∈ I, a i * den (I.erase i) b h z
  rw [hsum, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : 1-b i*z ≠ 0 := by
    intro h0
    have h1 := hz i hi
    rw [← sub_eq_zero.mp h0, norm_one] at h1
    exact lt_irrefl _ h1
  unfold den
  rw [← I.prod_erase_mul (fun j => (1-b j*z)^(h j+1)) hi]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hne), mul_comm]

/-- A finite expansion allows only finitely many reciprocal poles. See `thm:finite`. -/
theorem finitePoles (s : ℝ) (g : ℕ → ℂ) (X : Set ℝ) (hs : 0 < s)
    (hf : Fits s g) (hp : Poles s g X) : X.Finite := by
  obtain ⟨I,a,b,h,e,C,p,hc,he,hg⟩ := hf
  obtain ⟨U,F,h₀,hu,hl,ha,hf,hX⟩ := hp
  obtain ⟨H,hH,hh⟩ := clearing s g I a b h e C p U F hs hc he hg h₀ hu hl ha hf
  refine ((I.finite_toSet).image (fun i => (b i).re)).subset ?_
  intro x hx
  obtain ⟨hpos,hb,z,m,hz,ht,hm,hr⟩ := hX x hx
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hd : Tendsto (fun n => den I b h (z n)) atTop (𝓝 (den I b h (x:ℂ)⁻¹)) :=
    (denAnalytic I b h _).continuousAt.tendsto.comp ht
  have hh' : Tendsto (fun n => H (z n)) atTop (𝓝 (H (x:ℂ)⁻¹)) :=
    (hH _ hb).continuousAt.tendsto.comp ht
  have ht' : Tendsto (fun n => 1 - (x:ℂ) * z n) atTop (𝓝 0) := by
    simpa only [mul_inv_cancel₀ hx', sub_self] using
      (tendsto_const_nhds (x := (1:ℂ))).sub ((tendsto_const_nhds (x := (x:ℂ))).mul ht)
  have hvan : den I b h (x:ℂ)⁻¹ * m = 0 * H (x:ℂ)⁻¹ := by
    refine tendsto_nhds_unique (hd.mul hr) ((ht'.mul hh').congr ?_)
    intro n
    rw [← hh (z n) (hz n)]
    ring
  rw [zero_mul] at hvan
  have hden := (mul_eq_zero.mp hvan).resolve_right hm
  obtain ⟨i,hi,hi'⟩ := Finset.prod_eq_zero_iff.mp hden
  have heq : b i = (x:ℂ) := by
    have hne := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi')
    rw [← div_eq_mul_inv, eq_div_iff hx', one_mul] at hne
    exact hne.symm
  exact ⟨i,hi, by simp [heq]⟩

end HashimotoEdge
