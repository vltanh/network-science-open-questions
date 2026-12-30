module

public import MayerRatios.ValueFloor
public import MayerRatios.ValueCeiling

@[expose] public section

namespace MayerRatios

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace Value

open Soft Negative

variable {d : ℕ} {f : Space d → ℝ}

private def endValue (f : Space d → ℝ) := edgePressure (rooted f) (growth f)⁻¹

private lemma partial_error (hd : 0 < d) (hf : Repulsive f) {N : ℕ} (hN : 1 ≤ N) :
    dist (endValue f) (partialPressure (rooted f) N (growth f)⁻¹) ≤ 6 / Real.sqrt N := by
  have hr : 0 < (growth f)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  have h : partialPressure (rooted f) N (growth f)⁻¹ ≤ endValue f :=
    (edgeSum hd hf).1.sum_le_tsum _ (fun n _ => div_nonneg
      (mul_nonneg (coeff hd hf n) (pow_pos hr _).le) (by positivity))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact pressureTail hd hf N hN

/-- An amplitude-dependent endpoint is controlled by the uniform pressure tail. -/
private lemma continuous (hd : 0 < d) (hf : Repulsive f) :
    ContinuousOn (fun t : ℝ => endValue (fun x => t * f x)) (Set.Ioc 0 1) := by
  let g := fun (t : ℝ) x => t * f x
  let F := fun (N : ℕ) (t : ℝ) => partialPressure (rooted (g t)) N (growth (g t))⁻¹
  have h : TendstoUniformlyOn F (fun t => endValue (g t)) atTop (Set.Ioc 0 1) := by
    have ht : Tendsto (fun n : ℕ => 6 / Real.sqrt n) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_lt_nhds hε)] with n hn he
    exact fun t ht => (partial_error hd (Soft.scaled hf ht) hn).trans_lt he
  have hc (N : ℕ) : ContinuousOn (F N) (Set.Ioc 0 1) := by
    have hi : ContinuousOn (fun t => (growth (g t))⁻¹) (Set.Ioc 0 1) :=
      (growth_continuous hd hf).inv₀ (fun t _ => (Real.exp_pos _).ne')
    refine continuousOn_finsetSum (range N) fun n _ => ?_
    exact ((coefficient_continuous hf n).mul (hi.pow (n+1))).div_const _
  exact h.continuousOn (Eventually.of_forall hc).frequently

private lemma attained (hd : 0 < d) (hf : Repulsive f) {p : ℝ} (hp : 1/2 < p)
    (he : p ≤ endValue f) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, endValue (fun x => t*f x) = p := by
  let g := fun (t : ℝ) x => t * f x
  let G := fun t => 1/2 + 2 * Real.sqrt (2 * (1 - growth (g t) / Real.exp 1))
  have ht : Tendsto G (𝓝[>] 0) (𝓝 (1/2)) := by
    have hz := (((growth_zero hd hf).div_const (Real.exp 1)).const_sub 1).const_mul 2
    have hl := (hz.sqrt.const_mul 2).const_add (1/2)
    simpa only [div_self (Real.exp_pos _).ne',sub_self,mul_zero,Real.sqrt_zero,add_zero] using hl
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨a,ha,hg⟩ := (h.and (ht.eventually (eventually_lt_nhds hp))).exists
  have hs : Set.Icc a 1 ⊆ Set.Ioc 0 1 := fun t ht => ⟨ha.1.trans_le ht.1,ht.2⟩
  have hl : endValue (g a) ≤ p := (pressureCeiling hd (Soft.scaled hf ha)).2.trans hg.le
  have hu : p ≤ endValue (g 1) := by simpa [g] using he
  obtain ⟨t,ht',hp'⟩ := intermediate_value_Icc ha.2 ((continuous hd hf).mono hs)
    (show p ∈ Set.Icc (endValue (g a)) (endValue (g 1)) from ⟨hl,hu⟩)
  exact ⟨t,hs ht',hp'⟩

end Value

/-- The full interval of limiting absolute pressures occurs already on the line. -/
theorem edgeRange :
    {p : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ p = edgePressure (rooted f) (growth f)⁻¹} =
      Set.Ioc (1/2) 2 := by
  ext p
  constructor
  · rintro ⟨f,hf,rfl⟩
    have hs := (strictGrowth (by decide) hf).2.2
    have h : (Real.exp 1)⁻¹ < (growth f)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) (Real.exp_pos _)).mpr hs
    have hfloor := pressureFloor (by decide) hf
    exact ⟨lt_of_lt_of_le (by linarith) hfloor,(edgeSum (by decide) hf).2⟩
  · rintro ⟨hp,hp'⟩
    obtain ⟨hf,_,_,hg⟩ := hardRods zero_lt_one
    have he : p ≤ Value.endValue (fun x : Space 1 => if |x 0| < 1 then 1 else 0) := by
      rw [Value.endValue,hg,inv_div,(rodPressure zero_lt_one).2]
      exact hp'
    obtain ⟨t,ht,h⟩ := Value.attained (by decide) hf hp he
    exact ⟨_,Soft.scaled hf ht,h.symm⟩

end
end MayerRatios
