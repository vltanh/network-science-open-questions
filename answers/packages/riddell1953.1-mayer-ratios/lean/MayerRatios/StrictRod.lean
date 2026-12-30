module

public import MayerRatios.Profile

@[expose] public section

namespace MayerRatios

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace Negative

private def scaledDensity (U : ℝ → ℝ) (t : ℝ) := U t / (2+t*U t)

/-- Antiderivatives of the polynomial bounds for the radial profile and pressure gaps. -/
private def growthGain (δ g t : ℝ) :=
  δ * (t^2/2 - g*t^3 + (3*g^2/4)*t^4 - (g^3/5)*t^5) / 2

private def pressureLoss (δ g t : ℝ) :=
  δ * (t^3/3 - (g/2)*t^4 + (g^2/5)*t^5)

private lemma gain_deriv (δ g t : ℝ) :
    HasDerivAt (growthGain δ g) (δ*t*(1-g*t)^3/2) t := by
  have h := ((((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).const_mul g)).add
    ((hasDerivAt_pow 4 t).const_mul (3*g^2/4))).sub
    ((hasDerivAt_pow 5 t).const_mul (g^3/5))).const_mul δ).div_const 2
  convert h using 1
  · rfl
  norm_num
  ring

private lemma loss_deriv (δ g t : ℝ) :
    HasDerivAt (pressureLoss δ g) (δ*t^2*(1-g*t)^2) t := by
  have h := ((((hasDerivAt_pow 3 t).div_const 3).sub
    ((hasDerivAt_pow 4 t).const_mul (g/2))).add
    ((hasDerivAt_pow 5 t).const_mul (g^2/5))).const_mul δ
  convert h using 1
  · rfl
  norm_num
  ring

private lemma geometric_denominator {u : ℕ → ℝ} {g t : ℝ}
    (hg : 0 < g) (hg₁ : 1 ≤ g) (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n)
    (ht : 0 ≤ t) (hr : t < g⁻¹) :
    0 ≤ 1-g*t ∧ (1-g*t)*(2+t*stepSeries u t) ≤ 2 := by
  have h : g*t < 1 := by
    rw [inv_eq_one_div,lt_div_iff₀ hg,mul_comm] at hr
    exact hr
  have b : stepSeries u t ≤ (1-g*t)⁻¹ := by
    refine hasSum_le ?_ (series_sum hg hu ht hr).1.hasSum
      (hasSum_geometric_of_lt_one (by positivity) h)
    intro n
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hu n).2 (pow_nonneg ht _)
  rw [inv_eq_one_div,le_div_iff₀ (sub_pos.mpr h)] at b
  refine ⟨(sub_pos.mpr h).le,?_⟩
  linarith only [mul_le_mul_of_nonneg_left b ht,mul_le_mul_of_nonneg_right hg₁ ht,ht]

/-- The ODE surplus enters the radial derivative with a cubic denominator and the
pressure derivative with a quadratic denominator. -/
private lemma scaled_derivatives {U : ℝ → ℝ} {t a δ g : ℝ}
    (ht : 0 ≤ t) (hu : 0 < U t) (hδ : 0 ≤ δ)
    (hd : HasDerivAt U a t) (ha : (U t)^2 + t*(U t)^3/4 + δ*t ≤ a)
    (h0 : 0 ≤ 1-g*t) (h1 : (1-g*t)*(2+t*U t) ≤ 2) :
    let G := scaledDensity U
    ∃ c d : ℝ, HasDerivAt (fun y => G y * Real.exp (1-y*G y)) c t ∧
      HasDerivAt (fun y => 2*(y*G y)) d t ∧
      δ*t*(1-g*t)^3/2 ≤ c ∧ U t + δ*t^2*(1-g*t)^2 ≤ d := by
  intro G
  have hp : 0 < 2+t*U t := by positivity
  let b := (a*(2+t*U t) - U t*(0+(1*U t+t*a))) / (2+t*U t)^2
  have hb : HasDerivAt G b t :=
    hd.div ((hasDerivAt_const t 2).add ((hasDerivAt_id' t).mul hd)) hp.ne'
  have hw := (hasDerivAt_id' t).mul hb
  refine ⟨_,_,hb.mul (hw.const_sub 1).exp,hw.const_mul 2,?_⟩
  simp only [Pi.mul_apply,one_mul]
  have cap (n : ℕ) : (1-g*t)^n*(2+t*U t)^n ≤ 2^n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg h0 hp.le) h1 n
  constructor
  · have s : δ*t*(1-g*t)^3/2 ≤ b*(1-t*G t) - (G t)^2 := by
      apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
      calc
        _ ≤ 4*δ*t := by linarith only [mul_le_mul_of_nonneg_left (cap 3) (mul_nonneg hδ ht)]
        _ ≤ _ := by
          unfold b G scaledDensity
          field_simp
          linarith only [ha]
    have he : 1 ≤ Real.exp (1-t*G t) := by
      apply Real.one_le_exp_iff.mpr
      rw [sub_nonneg]
      unfold G scaledDensity
      rw [← mul_div_assoc,div_le_one hp]
      linarith
    have hs := s.trans (le_mul_of_one_le_left (le_trans (by positivity) s) he)
    linarith only [hs]
  · rw [← le_sub_iff_add_le']
    apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
    calc
      _ ≤ 4*δ*t^2 := by
        linarith only [mul_le_mul_of_nonneg_left (cap 2) (mul_nonneg hδ (sq_nonneg t))]
      _ ≤ _ := by
        unfold b G scaledDensity
        field_simp
        linarith only [mul_le_mul_of_nonneg_left ha ht]

/-- Integrate the two estimates up to each interior point before passing to the edge. -/
private lemma integrated_surplus {u : ℕ → ℝ} {g δ : ℝ}
    (hg : 0 < g) (hg₁ : 1 ≤ g) (hδ : 0 ≤ δ)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n) (h0 : u 0 = 1)
    (ho : ∀ n, convolution u u n + forward (convolution (convolution u u) u) n / 4 +
      (if n = 1 then δ else 0) ≤ (n+1:ℝ)*u (n+1)) :
    let G := scaledDensity (stepSeries u)
    ∀ x ∈ Set.Ico 0 g⁻¹, Real.exp 1/2 + growthGain δ g x ≤ G x * Real.exp (1-x*G x) ∧
      ∀ n, partialPressure u n x + pressureLoss δ g x ≤ 2*(x*G x) := by
  intro G
  let F := fun y => G y * Real.exp (1-y*G y)
  let W := fun y => 2*(y*G y)
  have rates (t : ℝ) (ht : t ∈ Set.Ico 0 g⁻¹) :
      ∃ c d, HasDerivAt F c t ∧ HasDerivAt W d t ∧
        δ*t*(1-g*t)^3/2 ≤ c ∧ stepSeries u t + δ*t^2*(1-g*t)^2 ≤ d := by
    obtain ⟨a,hd,ha⟩ := ode_surplus hg hu ho ht.1 ht.2
    have hp := (series_sum hg hu ht.1 ht.2).2
    obtain ⟨h₀,h₁⟩ := geometric_denominator hg hg₁ hu ht.1 ht.2
    exact scaled_derivatives ht.1 hp hδ hd ha h₀ h₁
  have hf : AntitoneOn (fun t => growthGain δ g t - F t) (Set.Ico 0 g⁻¹) := by
    refine decreasing _ ?_
    intro t ht
    obtain ⟨c,_,hc,_,hb,_⟩ := rates t ht
    exact ⟨_,sub_nonpos.mpr hb,(gain_deriv δ g t).sub hc⟩
  have hw (n : ℕ) : AntitoneOn
      (fun t => partialPressure u n t + pressureLoss δ g t - W t) (Set.Ico 0 g⁻¹) := by
    refine decreasing _ ?_
    intro t ht
    obtain ⟨_,d,_,hd,_,hb⟩ := rates t ht
    have h : (∑ i ∈ range n, u i * t^i) ≤ stepSeries u t :=
      (series_sum hg hu ht.1 ht.2).1.sum_le_tsum _ fun i _ =>
        mul_nonneg (zero_le_one.trans (hu i).1) (pow_nonneg ht.1 i)
    refine ⟨_,?_,((partial_deriv u n t).add (loss_deriv δ g t)).sub hd⟩
    exact sub_nonpos.mpr ((add_le_add_left h _).trans hb)
  have hzero : stepSeries u 0 = 1 := by
    rw [stepSeries,tsum_eq_single 0]
    · simp [h0]
    · intro n hn
      simp [zero_pow hn]
  have mem : 0 ∈ Set.Ico 0 g⁻¹ := ⟨le_rfl,inv_pos.mpr hg⟩
  intro x hx
  constructor
  · have h := hf mem hx hx.1
    have f₀ : F 0 = Real.exp 1/2 := by
      unfold F G scaledDensity
      rw [hzero]
      ring_nf
    have p₀ : growthGain δ g 0 = 0 := by simp [growthGain]
    simp only [f₀,p₀] at h
    change _ ≤ F x
    linarith
  · intro n
    have h := hw n mem hx hx.1
    have p₀ : partialPressure u n 0 + pressureLoss δ g 0 - W 0 = 0 := by
      simp [partialPressure,pressureLoss,W]
    simp only [p₀,sub_nonpos] at h
    exact h

private lemma endpoint_surplus {u : ℕ → ℝ} {g δ : ℝ}
    (hg : 0 < g) (hg₁ : 1 ≤ g) (hδ : 0 ≤ δ)
    (hu : ∀ n, 1 ≤ u n ∧ u n ≤ g^n) (h0 : u 0 = 1)
    (ho : ∀ n, convolution u u n + forward (convolution (convolution u u) u) n / 4 +
      (if n = 1 then δ else 0) ≤ (n+1:ℝ)*u (n+1))
    (hc : ∀ t ∈ Set.Ico 0 g⁻¹,
      let w := t * stepSeries u t / (2+t*stepSeries u t)
      w * Real.exp (1-w) ≤ t*g)
    (hs : Summable (fun n => u n * (g⁻¹)^(n+1) / (n+1:ℝ))) :
    Real.exp 1/2 + δ*(g⁻¹)^2/40 ≤ g ∧ edgePressure u g⁻¹ + δ*(g⁻¹)^3/30 ≤ 2 := by
  have bounds := integrated_surplus hg hg₁ hδ hu h0 ho
  have hr := inv_pos.mpr hg
  have hg0 : growthGain δ g g⁻¹ = δ*(g⁻¹)^2/40 := by
    unfold growthGain
    field_simp
    ring
  have hl0 : pressureLoss δ g g⁻¹ = δ*(g⁻¹)^3/30 := by
    unfold pressureLoss
    field_simp
    ring
  rw [← hg0,← hl0]
  constructor
  · have ht := (gain_deriv δ g g⁻¹).continuousAt
    refine le_of_tendsto (x := 𝓝[<] g⁻¹)
      ((ht.tendsto.mono_left nhdsWithin_le_nhds).const_add _) ?_
    filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₀ ht
    have h : t ∈ Set.Ico 0 g⁻¹ := ⟨h₀.le,ht⟩
    apply (bounds t h).1.trans
    apply (mul_le_mul_iff_right₀ h₀).mp
    unfold scaledDensity
    rw [← mul_assoc,← mul_div_assoc]
    exact hc t h
  · refine le_of_tendsto (hs.hasSum.tendsto_sum_nat.add_const _) (Eventually.of_forall fun n => ?_)
    have ht := (partial_deriv u n g⁻¹).continuousAt.add (loss_deriv δ g g⁻¹).continuousAt
    refine le_of_tendsto (x := 𝓝[<] g⁻¹) (ht.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₀ ht
    have h : t ∈ Set.Ico 0 g⁻¹ := ⟨h₀.le,ht⟩
    refine ((bounds t h).2 n).trans ?_
    have hp := (series_sum hg hu h₀.le ht).2
    unfold scaledDensity
    rw [← mul_div_assoc]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (by linarith))

/-- The excess of u₂ over its rod value bounds both endpoint gaps. -/
lemma rod_margins {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let δ := 2*rooted f 2 - 9/4
    let r := (growth f)⁻¹
    Real.exp 1/2 + δ*r^2/40 ≤ growth f ∧ edgePressure (rooted f) r + δ*r^3/30 ≤ 2 := by
  intro δ r
  let u := rooted f
  obtain ⟨h0,h1,hu⟩ := initialGrowth hd hf
  have hδ : 0 ≤ δ := by unfold δ; linarith
  have hg : 0 < growth f := Real.exp_pos _
  have hb := (growthBounds hd hf).2.2.1
  have hg₁ : 1 ≤ growth f := by simpa using (hb 1).1.trans (hb 1).2
  have ho (n : ℕ) :
      convolution u u n + forward (convolution (convolution u u) u) n / 4 +
        (if n = 1 then δ else 0) ≤ (n+1:ℝ)*u (n+1) := by
    by_cases e : n = 1
    · subst n
      norm_num [convolution,forward,sum_range_succ,h0,h1,δ,u]
    · rw [ite_eq_right e,add_zero]
      exact universalODE hd hf n
  exact endpoint_surplus hg hg₁ hδ hb h0 ho
    (fun t ht => (radialProfile hd hf t ht.1 ht.2).2) (MayerRatios.edgeSum hd hf).1

end Negative

/-- A strict gap in the triangle comparison forces strict radial bounds. -/
theorem strictRod {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (hu : 9/8 < rooted f 2) :
    Real.exp 1 / 2 < growth f ∧ edgePressure (rooted f) (growth f)⁻¹ < 2 := by
  have hδ : 0 < 2*rooted f 2 - 9/4 := by linarith
  have hr : 0 < (growth f)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  obtain ⟨h₁,h₂⟩ := Negative.rod_margins hd hf
  exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h₁,
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h₂⟩

end
end MayerRatios
