module

public import ReceiverTest.Reference
public import ReceiverTest.Stochastic
public import ReceiverTest.DyadMean

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma dense_growth {x : Odds} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hh : ∀ᶠ i in atTop, Real.log (k i) ^ 10 ≤ degree x (k i)) :
    Tendsto (fun i => degree x (k i)) atTop atTop := by
  apply tendsto_atTop_mono' atTop hh
  exact (tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))

/-- The score estimates imply the likelihood reduction above the cutoff. See `cor:large`. -/
lemma dense_reduction {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hq : scoreEstimates x b P) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hh : ∀ᶠ i in atTop, Real.log (k i) ^ 10 ≤ degree x (k i)) :
    negligible (fun i => P (k i)) (fun i => Real.sqrt (k i))
      (fun i ω => receiverGain ω.1 -
        (quadraticScore (x (k i)) (b (k i)) ω.1 + k i*(phi (degree x (k i))-1))) := by
  have h₁ : negligible (fun i => P (k i)) (fun i => Real.sqrt (k i))
      (fun i ω => receiverGain ω.1 - quadraticScore (x (k i)) (b (k i)) ω.1 -
        columnRemainder (x (k i)) (b (k i)) ω.1) := by
    intro δ hδ ε hε
    filter_upwards [hh,hk.eventually (hq.2.2 δ hδ ε hε)] with i hi h
    exact h hi
  have h₂ : negligible (fun i => P (k i)) (fun i => Real.sqrt (k i))
      (fun i ω => columnRemainder (x (k i)) (b (k i)) ω.1 - k i*(phi (degree x (k i))-1)) := by
    obtain ⟨C,_,hC⟩ := hq.2.1
    intro δ hδ ε hε
    have h₀ : Tendsto (fun i => (C/δ^2)/Real.sqrt (degree x (k i))) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (dense_growth hk hh)).const_div_atTop _
    filter_upwards [hh,hk.eventually hC,hk.eventually (eventually_gt_atTop 0),
      h₀.eventually_lt_const hε] with i hi hc hn he
    let f := fun A => columnRemainder (x (k i)) (b (k i)) A - k i*(phi (degree x (k i))-1)
    have ht : 0 < δ * Real.sqrt (k i) := by positivity
    apply lt_of_le_of_lt _ he
    apply (markov_square (P (k i)) (fun ω => f ω.1) _ ht
      (integrable_graph _ (fun A => f A ^ 2))).trans
    apply (div_le_div_of_nonneg_right (hc hi) (sq_nonneg (δ * Real.sqrt (k i)))).trans
    apply le_of_eq
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hs : 0 < (k i : ℝ) := by positivity
    field_simp
  refine h₁.combine h₂ ?_
  intro i ω
  rw [show receiverGain ω.1 - (quadraticScore (x (k i)) (b (k i)) ω.1 +
    k i*(phi (degree x (k i))-1)) = (receiverGain ω.1 -
    quadraticScore (x (k i)) (b (k i)) ω.1 - columnRemainder (x (k i)) (b (k i)) ω.1) +
    (columnRemainder (x (k i)) (b (k i)) ω.1 - k i*(phi (degree x (k i))-1)) by ring]
  exact abs_add_le _ _

/-- Uniform normal approximation to the likelihood above the cutoff. See `cor:large`. -/
lemma dense_normal {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hq : scoreEstimates x b P) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hh : ∀ᶠ i in atTop, Real.log (k i) ^ 10 ≤ degree x (k i)) :
    Tendsto (fun i => kolmogorov
      (fun t => receiverCDF (P (k i)) (k i * phi (degree x (k i)) + Real.sqrt (k i)*t))
      (fun t => normalCDF (t/Real.sqrt 2))) atTop (𝓝 0) := by
  let Q := fun i (ω : Row (k i)) => quadraticScore (x (k i)) (b (k i)) ω.1
  let Z := fun i ω => Q i ω + k i*(phi (degree x (k i))-1)
  let m := fun i => k i * phi (degree x (k i))
  let s := fun i => Real.sqrt (k i)
  have h₀ (i) : 0 ≤ s i := Real.sqrt_nonneg _
  refine stochastic_transfer (fun i => P (k i)) Z (fun _ ω => receiverGain ω.1) m s 2
    (by norm_num) h₀ (dense_reduction hq hk hh) ?_
  refine normal_cdf_of_char _ Z m s 2 (fun _ => measurable_of_countable _) h₀
    ((hk.eventually (eventually_gt_atTop 0)).mono fun i hi =>
      Real.sqrt_pos.mpr (by exact_mod_cast hi)) (by norm_num) ?_
  intro t
  apply ((chi_char_limit t).comp hk).congr_dist
  obtain ⟨C,_,hC⟩ := hq.1 t
  have h : Tendsto (fun i => C/Real.sqrt (degree x (k i))) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (dense_growth hk hh)).const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hh,hk.eventually hC] with i hi hc
  rw [dist_comm,dist_eq_norm,show (fun ω => (Z i ω - m i)/s i) =
    (fun ω => (Q i ω - k i)/Real.sqrt (k i)) by funext ω; unfold Z m s; ring]
  exact hc hi

end ReceiverTest
