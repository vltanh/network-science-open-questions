module

public import ReceiverTest.PoissonTotal
public import ReceiverTest.Stochastic
public import ReceiverTest.DyadMean

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma coupled_counts {x : Odds} {b : ℕ → ℝ} {P : Rows}
    (hl : coupled x b P) (n : ℕ) :
    HasLaw (fun ω => ω.2) (poissonRow n (degree x n)) (P n) :=
  ⟨measurable_snd.aemeasurable,(hl n).2.2⟩

lemma total_control {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    negligible (fun i => P (k i)) s
      (fun i ω => D (k i*degree x (k i)) (∑ j, (ω.2 j:ℝ))) := by
  intro δ hδ ε hε
  have h₀ : Tendsto (fun i => 2/(δ*s i)) atTop (𝓝 0) :=
    (hs.const_mul_atTop hδ).const_div_atTop 2
  filter_upwards [h₀.eventually_lt_const hε,hk.eventually (eventually_gt_atTop 0),
    hs.eventually_gt_atTop 0] with i hi hn hpos
  let n := k i
  let d := degree x n
  have hp : 0 < d := degree_pos hc hn
  have hnd : 0 < (n:ℝ)*d := mul_pos (Nat.cast_pos.mpr hn) hp
  have hi' := total_deviance n d hn hp
  have hlaw := coupled_counts hl n
  let f := fun Y : Fin n → ℕ => D (n*d) (∑ j, (Y j:ℝ))
  have hnn (ω : Row n) : 0 ≤ f ω.2 := (quadratic_bounds _ _ (by positivity) hnd).1
  have hsum : (∫ ω, f ω.2 ∂P n) ≤ 2 :=
    (hlaw.integral_comp hi'.1.aestronglyMeasurable).trans_le hi'.2
  have ht : 0 < δ * s i := by positivity
  apply lt_of_le_of_lt _ hi
  refine (markov_event (P n) _ (fun ω => f ω.2) _ ht
    (hlaw.integrable_comp hi'.1) hnn ?_).trans (div_le_div_of_nonneg_right hsum ht.le)
  intro ω hw
  change δ * s i < |f ω.2| at hw
  rw [abs_of_nonneg (hnn ω)] at hw
  exact hw.le

lemma sparse_reduction {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) (hs : couplingEstimate x P)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hlow : ∀ᶠ i in atTop, degree x (k i) < Real.log (k i) ^ 10)
    (hcount : Tendsto (fun i => (k i : ℝ)*degree x (k i)) atTop atTop) :
    negligible (fun i => P (k i)) (fun i => Real.sqrt (k i))
      (fun i ω => receiverGain ω.1 - poissonSum (degree x (k i)) ω.2) := by
  have h₁ : negligible (fun i => P (k i)) (fun i => Real.sqrt (k i))
      (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2) := by
    intro δ hδ ε hε
    obtain ⟨M,_,hM⟩ := hs δ hδ ε hε
    filter_upwards [hlow,hcount.eventually (eventually_ge_atTop M),hk.eventually hM]
      with i h₀ h₁ h₂
    exact h₂ h₀ h₁
  have h₂ : negligible (fun i => P (k i)) (fun i => Real.sqrt (k i))
      (fun i ω => D (k i*degree x (k i)) (∑ j, (ω.2 j:ℝ))) :=
    total_control hc hl hk (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
  refine h₁.combine h₂ ?_
  intro i ω
  convert abs_sub (receiverGain ω.1 - poissonGain (degree x (k i)) ω.2)
    (D (k i*degree x (k i)) (∑ j, (ω.2 j:ℝ))) using 2
  unfold poissonGain
  ring

lemma sparse_normal {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) (hs : couplingEstimate x P)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hlow : ∀ᶠ i in atTop, degree x (k i) < Real.log (k i) ^ 10)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i))
    (v : ℝ) (hv : 0 < v)
    (hvar : Tendsto (fun i => devianceVariance (degree x (k i))) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov
      (fun t => receiverCDF (P (k i)) (k i * phi (degree x (k i)) + Real.sqrt (k i)*t))
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by
  have hcount : Tendsto (fun i => (k i : ℝ)*degree x (k i)) atTop atTop := by
    obtain ⟨a,ha,h⟩ := hpos
    have hm : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
    apply tendsto_atTop_mono' atTop _ (hm.atTop_mul_const ha)
    exact h.mono fun i hi => mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
  have small := sparse_reduction hc hl hs hk hlow hcount
  refine stochastic_transfer (fun i => P (k i)) (fun i ω => poissonSum (degree x (k i)) ω.2)
    (fun _ ω => receiverGain ω.1) (fun i => k i * phi (degree x (k i)))
    (fun i => Real.sqrt (k i)) v hv (fun _ => Real.sqrt_nonneg _) small ?_
  apply (independentNormal k (fun i => degree x (k i)) v hk hpos hv hvar).congr
  intro i
  congr 1
  funext t
  exact ((coupled_counts hl (k i)).measureReal_eq
    (p := fun y => poissonSum (degree x (k i)) y ≤ k i*phi (degree x (k i))+Real.sqrt (k i)*t)
      MeasurableSet.of_discrete).symm

end ReceiverTest
