module

public import ReceiverTest.RareSamples

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Matching

variable {x : Odds} {b : ℕ → ℝ} {R : CellRows} [∀ n, IsProbabilityMeasure (R n)]
    {k : ℕ → ℕ} {a : ℝ}

attribute [local instance] aggregate_prob

def total {n : ℕ} (ω : Row n) := ∑ j, ω.2 j

lemma exact_total {n : ℕ} {ω : Row n} (h : columnTotals ω.1 = ω.2) :
    (total ω:ℝ) = arcCount ω.1 := by
  rw [total,← h,Nat.cast_sum]
  simp only [incoming_nat,sum_incoming]

omit [∀ n, IsProbabilityMeasure (R n)] in
lemma total_distribution (hc : comparable x b) (hr : cellBounds x b R) {n : ℕ} (hn : 0 < n) :
    HasLaw total (poissonMeasure (n * degree x n).toNNReal) (aggregate R n) := by
  have hy : HasLaw Prod.snd (poissonRow n (degree x n)) (aggregate R n) :=
    ⟨measurable_snd.aemeasurable,(hr.1 n).2.2⟩
  exact (total_law n _ (degree_pos hc hn)).comp hy

lemma total_ratio (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun w : Samples k => (total w.2:ℝ) / (k w.1 * degree x (k w.1)))
      (rows R k) (𝓝 1) := by
  let T := fun i => k i * degree x (k i)
  have hp := hk.eventually (eventually_gt_atTop 0)
  have hx (i) (hi : 0 < k i) : 0 < T i := mul_pos (by positivity) (degree_pos hc hi)
  have he (i) (hi : 0 < k i) :=
    centered_second (hx i hi) (total_distribution hc hr hi)
  have hl : Tendsto (fun i => 1/T i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  let X := fun i (ω : Row (k i)) => ((total ω:ℝ)-T i)^2 / (T i)^2
  have hs : Tendsto (fun w : Samples k => X w.1 w.2) (rows R k) (𝓝 0) := by
    apply small_nonneg (fun i => aggregate R (k i)) X
    · filter_upwards [hp] with i hi
      exact ⟨(he i hi).1.div_const _,fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)⟩
    refine hl.congr' ?_
    filter_upwards [hp] with i hi
    have hi' := hx i hi
    unfold X
    rw [integral_div,(he i hi).2]
    field_simp
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hs.eventually (gt_mem_nhds (sq_pos_of_pos hδ)),(indices _).eventually hp]
    with w hw hi
  have hi' := hx w.1 hi
  change ((total w.2:ℝ)-T w.1)^2 / (T w.1)^2 < δ^2 at hw
  rw [← div_pow,sub_div,div_self hi'.ne'] at hw
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by rw [sq_abs]; exact hw)

lemma arc_ratio (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun w : Samples k => arcCount w.2.1 / (k w.1 * degree x (k w.1)))
      (rows R k) (𝓝 1) := by
  refine (total_ratio hc hr hk ht).congr' ?_
  filter_upwards [column_exact hr hd] with w hw
  rw [exact_total hw]

lemma sample_ratio (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun w : Samples k => sampleDegree w.2.1 / degree x (k w.1))
      (rows R k) (𝓝 1) := by
  simpa only [sampleDegree,div_div_eq_mul_div,div_div] using arc_ratio hc hr hk hd ht

lemma row_indices (R : CellRows) [∀ n, IsProbabilityMeasure (R n)] (k : ℕ → ℕ) :
    Tendsto Sigma.fst (rows R k) atTop := indices _

lemma arc_growth (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun w : Samples k => arcCount w.2.1) (rows R k) atTop := by
  have hi := row_indices R k
  have h := (arc_ratio hc hr hk hd ht).pos_mul_atTop one_pos (ht.comp hi)
  refine h.congr' ?_
  filter_upwards [(ht.comp hi).eventually (eventually_gt_atTop 0)] with w hw
  exact div_mul_cancel₀ _ (ne_of_gt hw)

lemma sample_small (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun w : Samples k => sampleDegree w.2.1) (rows R k) (𝓝[>] 0) := by
  have hi := row_indices R k
  have h := (sample_ratio hc hr hk hd ht).mul (hd.comp hi)
  rw [one_mul] at h
  have hp := (hk.comp hi).eventually (eventually_gt_atTop 0)
  refine tendsto_nhdsWithin_iff.mpr ⟨h.congr' ?_,?_⟩
  · filter_upwards [hp] with w hw
    exact div_mul_cancel₀ _ (degree_pos hc hw).ne'
  filter_upwards [hp,(arc_growth hc hr hk hd ht).eventually (eventually_gt_atTop 0)] with w hw hu
  exact div_pos hu (Nat.cast_pos.mpr hw)

lemma incidence_relative (hc : comparable x b) (hr : cellBounds x b R) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    Tendsto (fun w : Samples k => incidenceExcess w.2.1 / arcCount w.2.1)
      (rows R k) (𝓝 0) := by
  have h := (incidence_ratio hc hr hk hd).div (arc_ratio hc hr hk hd ht) one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(ht.comp (row_indices R k)).eventually (eventually_gt_atTop 0)] with w hw
  exact div_div_div_cancel_right₀ (ne_of_gt hw) _ _

end

end ReceiverTest.Rare
