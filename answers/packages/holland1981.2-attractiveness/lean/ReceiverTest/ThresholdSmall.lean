module

public import ReceiverTest.SparseLimit

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ}

private lemma bounded_total (hc : comparable x b) (hl : coupled x b P)
    (hk : Tendsto k atTop atTop) (B : ℝ)
    (hB : ∀ i, (k i:ℝ)*degree x (k i) ≤ B) :
    negligible (fun i => P (k i)) (fun i => (k i:ℝ)) (fun _ ω => receiverGain ω.1) := by
  obtain ⟨C,hC,h₁⟩ := degreeComparison x b P hc hl
  have h₀ : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hr : Tendsto (fun i => Real.log (k i) / k i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h₀
  intro δ hδ ε hε
  have hh : Tendsto (fun i => (4*C*B*(Real.log (k i)/k i) + 2/k i) / δ) atTop (𝓝 0) := by
    simpa using ((hr.const_mul (4*C*B)).add (h₀.const_div_atTop 2)).div_const δ
  filter_upwards [hh.eventually_lt_const hε,hk.eventually h₁,hk.eventually_gt_atTop 0]
    with i hi hp hn
  let n := k i
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl₀ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
  have hi₀ := integrable_graph (P n) receiverGain
  have hi₁ := integrable_graph (P n) arcCount
  have hu : (∫ ω, arcCount ω.1 ∂P n) ≤ C*B := by
    have he : (∫ ω, arcCount ω.1 ∂P n) / n ≤ C*degree x n := hp.2.1
    rw [div_le_iff₀ hn₀] at he
    exact he.trans (by convert mul_le_mul_of_nonneg_left (hB i) hC.le using 1; unfold n; ring)
  have hv : (∫ ω, receiverGain ω.1 ∂P n) ≤ 4*C*B*Real.log n + 2 := by
    have hupper : (∫ ω, receiverGain ω.1 ∂P n) ≤
        ∫ ω, 4*arcCount ω.1*Real.log n + 2 ∂P n :=
      integral_mono hi₀ (((hi₁.const_mul 4).mul_const _).add (integrable_const 2))
        fun ω => (finiteGain _ hn).2
    rw [integral_add ((hi₁.const_mul 4).mul_const _) (integrable_const 2),
      integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul] at hupper
    exact hupper.trans (by linarith only [mul_le_mul_of_nonneg_right hu hl₀])
  apply lt_of_le_of_lt _ hi
  have ht := mul_pos hδ hn₀
  refine (markov_event (P n) _ _ _ ht hi₀ (fun _ => (finiteGain _ hn).1) ?_).trans ?_
  · intro ω hω
    change δ*n < |receiverGain ω.1| at hω
    rw [abs_of_nonneg (finiteGain _ hn).1] at hω
    exact hω.le
  apply (div_le_div_of_nonneg_right hv ht.le).trans
  apply le_of_eq
  change _ = (4*C*B*(Real.log n/n)+2/n)/δ
  field_simp

private lemma many_arcs (hc : comparable x b) (hl : coupled x b P) (hs : couplingEstimate x P)
    (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => (k i:ℝ)*degree x (k i)) atTop atTop) :
    negligible (fun i => P (k i)) (fun i => (k i:ℝ)) (fun _ ω => receiverGain ω.1) := by
  have hlog : Tendsto (fun i => Real.log (k i) ^ 10) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
  have hlow : ∀ᶠ i in atTop, degree x (k i) < Real.log (k i) ^ 10 := by
    filter_upwards [hlog.eventually_gt_atTop 1, hd.eventually_lt_const one_pos] with i hi hj
    exact hj.trans hi
  have h₁ : negligible (fun i => P (k i)) (fun i => (k i:ℝ))
      (fun i ω => receiverGain ω.1 - poissonSum (degree x (k i)) ω.2) := by
    intro δ hδ ε hε
    filter_upwards [sparse_reduction hc hl hs hk hlow ht δ hδ ε hε,hk.eventually_ge_atTop 1]
      with i hi hn
    apply lt_of_le_of_lt (measureReal_mono ?_) hi
    intro ω hω
    have hm : Real.sqrt (k i) ≤ (k i:ℝ) := by
      have h : (1:ℝ) ≤ k i := by exact_mod_cast hn
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (k i))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm hδ.le) hω
  have h₂ : negligible (fun i => P (k i)) (fun i => (k i:ℝ))
      (fun i ω => poissonSum (degree x (k i)) ω.2) := by
    intro δ hδ ε hε
    have hφ := phi_small ((hk.eventually_gt_atTop 0).mono fun i h => degree_pos hc h) hd
    have hv : Tendsto (fun i => phi (degree x (k i))/δ) atTop (𝓝 0) := by
      simpa using hφ.div_const δ
    filter_upwards [hv.eventually_lt_const hε,hk.eventually_gt_atTop 0] with i hi hn
    let n := k i
    let d := degree x n
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hp : 0 < d := degree_pos hc hn
    have hnn (ω : Row n) : 0 ≤ poissonSum d ω.2 :=
      sum_nonneg fun _ _ => (quadratic_bounds _ d (Nat.cast_nonneg _) hp).1
    obtain ⟨hint,heq⟩ := sum_deviance n d hp
    have h := coupled_counts hl n
    have hu : (∫ ω, poissonSum d ω.2 ∂P n) = n*phi d :=
      (h.integral_comp hint.aestronglyMeasurable).trans heq
    apply lt_of_le_of_lt _ hi
    refine (markov_event (P n) _ _ _ (mul_pos hδ hn₀)
      (h.integrable_comp hint) hnn ?_).trans ?_
    · intro ω hw
      change δ*n < |poissonSum d ω.2| at hw
      rw [abs_of_nonneg (hnn ω)] at hw
      exact hw.le
    change (∫ ω, poissonSum d ω.2 ∂P n)/(δ*n) ≤ phi d/δ
    rw [hu]
    apply le_of_eq; field_simp
  refine h₁.combine h₂ ?_
  intro i ω
  simpa only [sub_zero] using abs_sub_le (receiverGain ω.1)
    (poissonSum (degree x (k i)) ω.2) 0

/-- The likelihood gain divided by network size vanishes in probability along subsequences of vanishing degree. See `eq:independent`. -/
theorem vanishingDegree (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P) (hs : couplingEstimate x P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P (k i)).real {ω | ε*k i < |receiverGain ω.1|}) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro l hl'
  by_cases h : Tendsto (fun j => (k (l j):ℝ)*degree x (k (l j))) atTop atTop
  · exact ⟨id,negligible_tendsto (many_arcs hc hl hs (hk.comp hl') (hd.comp hl') h) ε hε⟩
  rw [tendsto_atTop] at h
  obtain ⟨B,hB⟩ := not_forall.mp h
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hB)
  exact ⟨r,negligible_tendsto (bounded_total hc hl ((hk.comp hl').comp hr) B
    (fun i => le_of_not_ge (hr' i))) ε hε⟩

end ReceiverTest
