module

public import ReceiverTest.RareTotal
public import ReceiverTest.IsolateCorrection
public import ReceiverTest.IsolateMatchingLimit

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Rare
attribute [local instance] aggregate_prob

theorem rareExact (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (_hc : comparable x b) (hr : cellBounds x b R)
    (k : ℕ → ℕ) (_hk : Tendsto k atTop atTop) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0)) :
    Tendsto (fun i => (aggregate R (k i)).real {ω | columnTotals ω.1 ≠ ω.2}) atTop (𝓝 0) := by
  exact (high _).mp (column_exact hr hd)

theorem rareMatching (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hc : comparable x b) (hr : cellBounds x b R)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 0)) :
    Tendsto (fun i => (aggregate R (k i)).real {ω | incidenceExcess ω.1 ≠ 0}) atTop (𝓝 0) := by
  exact (high _).mp (matching hc hr hk ht)

theorem rareExpanded (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hc : comparable x b) (hr : cellBounds x b R)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 0))
    (ht : Tendsto (fun i => k i * degree x (k i)) atTop atTop) :
    negligible (fun i => aggregate R (k i)) (fun _ => 1)
      (fun i ω => receiverGain ω.1 - poissonGain (degree x (k i)) ω.2 - 1) := by
  apply negligible_of_limit
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η,hη,he⟩ := isolateCorrection (ε/2) (by positivity)
  have hi := row_indices R k
  have hp := (hk.comp hi).eventually (eventually_gt_atTop 0)
  have hg := arc_growth hc hr hk hd ht
  have hs := tendsto_nhds_of_tendsto_nhdsWithin (sample_small hc hr hk hd ht)
  have hu := incidence_relative hc hr hk hd ht
  filter_upwards [column_exact hr hd,no_mutual hc hr hk hd,hp,
    hg.eventually (eventually_ge_atTop (1/η)),hg.eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds hη),hu.eventually (gt_mem_nhds hη)]
    with w hw hm hn hN h₀ hd' hu'
  have hl : 1 ≤ η * arcCount w.2.1 := by rw [mul_comm];exact (div_le_iff₀ hη).mp hN
  have hh : arcCount w.2.1 ≤ η * k w.1 := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hd' |>.le
  have hf := ((div_lt_iff₀ h₀).mp hu').le
  rw [Real.dist_eq,sub_zero,← hw]
  exact (he _ _ hl hh hm hf _ (degree_pos hc hn)).trans_lt (by linarith)

end

end ReceiverTest
