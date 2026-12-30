module

public import MayerRatios.SoftEnvelope

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

namespace SumLaw

variable {t : ℝ}

def term (f : Space 1 → ℝ) (t r : ℝ) (n : ℕ) (L : ℝ) :=
  Real.exp (-r*L) * gasCoeff f (sectionBox L) (n+1) * Real.exp t^(n+1)

def value (f : Space 1 → ℝ) (t r L : ℝ) :=
  Real.exp (-r*L) * (realPartition f (sectionBox L) t - 1)

lemma sum (hf : Law f) (r t L : ℝ) :
    HasSum (fun n => term f t r n L) (value f t r L) := by
  simpa only [value,term,mul_assoc] using (partition_tail hf t L).mul_left (Real.exp (-r*L))

lemma term_int (hf : Law f) (hr : physicalPressure f t < r) (n : ℕ) :
    IntegrableOn (term f t r n) (Set.Ici 0) :=
  (Soft.transform hf ((strictlyPositive hf t).trans hr) n).1.mul_const _

lemma term_pos (hf : Law f) (t r : ℝ) (n : ℕ) (L : ℝ) :
    0 ≤ term f t r n L :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (section_nonneg hf.toRepulsive _ L))
    (pow_nonneg (Real.exp_pos _).le _)

lemma integrable (hf : Law f) (hr : physicalPressure f t < r) :
    IntegrableOn (value f t r) (Set.Ici 0) := by
  have hh : AEStronglyMeasurable (value f t r) (volume.restrict (Set.Ici 0)) := by
    have h : value f t r = fun L => ∑' n, term f t r n L :=
      funext fun L => (sum hf r t L).tsum_eq.symm
    rw [h]
    exact AEStronglyMeasurable.tsum (fun n => (term_int hf hr n).aestronglyMeasurable)
  let P := physicalPressure f t
  have hi : IntegrableOn (fun L : ℝ => Real.exp (12*P) * Real.exp ((P-r)*L)) (Set.Ici 0) :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi
      (sub_neg.mpr hr) 0)).const_mul _
  refine hi.mono_nonneg hh (.of_forall (fun L =>
    (sum hf r t L).nonneg (fun n => term_pos hf _ _ n L))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
  refine (mul_le_mul_of_nonneg_left
    ((sub_le_self _ zero_le_one).trans (envelope hf t L hL).2)
      (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  unfold P
  ring

def transform (f : Space 1 → ℝ) (t r : ℝ) := ∫ L : ℝ in Set.Ici 0, value f t r L

lemma laplace (hf : Law f) (hr : physicalPressure f t < r) :
    HasSum (fun n => walk f r n (gap f) * Real.exp t^n)
      (r^2 / Real.exp t * transform f t r) := by
  have hi := integrable hf hr
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ici 0))
    (F := term f t r) (f := value f t r) (term f t r)
    (fun n => (term_int hf hr n).aestronglyMeasurable)
    (fun n => .of_forall (fun L => (Real.norm_of_nonneg (term_pos hf t r n L)).le))
    (.of_forall fun L => (sum hf r t L).summable)
    (by simp only [(sum hf r t _).tsum_eq]; exact hi)
    (.of_forall (sum hf r t))
  refine (h.mul_left (r^2 / Real.exp t)).congr_fun ?_
  intro n
  dsimp only [term]
  rw [integral_mul_const,(Soft.transform hf ((strictlyPositive hf t).trans hr) n).2,
    pow_succ (Real.exp t) n]
  have hr' := (strictlyPositive hf t).trans hr
  field_simp


lemma lower (hf : Law f) (hr : physicalPressure f t < r) :
    (r-physicalPressure f t)⁻¹ - r⁻¹ ≤ transform f t r := by
  let P := physicalPressure f t
  have hr' := (strictlyPositive hf t).trans hr
  have aux (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun L : ℝ => Real.exp (-a*L)) (Set.Ici 0) ∧
      (∫ L : ℝ in Set.Ici 0, Real.exp (-a*L)) = a⁻¹ := by
    refine ⟨Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) _),?_⟩
    rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr ha),mul_zero,
      Real.exp_zero,neg_div_neg_eq,one_div]
  obtain ⟨h₁,h₁'⟩ := aux (r-P) (sub_pos.mpr hr)
  obtain ⟨h₂,h₂'⟩ := aux r hr'
  rw [← h₁',← h₂',← integral_sub h₁ h₂]
  refine setIntegral_mono_on (h₁.sub h₂) (integrable hf hr) measurableSet_Ici ?_
  intro L hL
  dsimp only [value, Pi.sub_apply]
  rw [mul_sub,mul_one,show -(r-P)*L = -r*L+L*P by ring,Real.exp_add]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (envelope hf t L hL).1 (Real.exp_pos _).le) le_rfl

lemma divergence (hf : Law f) (t : ℝ) :
    Tendsto (fun r => r^2/Real.exp t * transform f t r)
      (𝓝[>] (physicalPressure f t)) atTop := by
  let P := physicalPressure f t
  have hp : 0 < P := strictlyPositive hf t
  have ha : Tendsto (fun r => r-P) (𝓝[>] P) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto id (𝓝[>] P) (𝓝 P) from
        tendsto_id'.mpr nhdsWithin_le_nhds).sub_const P
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx
  have h : Tendsto (transform f t) (𝓝[>] P) atTop := by
    have hv : Tendsto (fun r => r⁻¹) (𝓝[>] P) (𝓝 P⁻¹) :=
      (continuousAt_inv₀ hp.ne').continuousWithinAt
    have ht := (tendsto_inv_nhdsGT_zero.comp ha).atTop_add hv.neg
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (sub_eq_add_neg _ _).symm.trans_le (lower hf hx)
  refine Tendsto.pos_mul_atTop (C := P^2/Real.exp t) (by positivity) ?_ h
  exact (show Continuous (fun r : ℝ => r^2/Real.exp t) by fun_prop).continuousWithinAt

end SumLaw

end
end MayerRatios.Soft
