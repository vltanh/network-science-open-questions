module

public import ReceiverTest.MutualMean
public import ReceiverTest.SparseScale
public import ReceiverTest.Stochastic

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Margins Matching

lemma sparse_uniform (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hc : comparable x b) (hr : cellBounds x b R) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, degree x n < Real.log n ^ 10 →
    (aggregate R n).real {ω | δ*Real.sqrt n < |receiverGain ω.1 - poissonGain (degree x n) ω.2|} < ε := by
  obtain ⟨K,hK,he⟩ := hr.2.2
  obtain ⟨_,C,_,hC,h⟩ := id hc
  have hC' : 0 < C := by linarith
  filter_upwards [sparse_scales C K hC δ ε hδ hε] with n hn
  intro hsmall
  let B := C*Real.log n ^ 10
  obtain ⟨hn,hB,hb,hδ',hε'⟩ := hn
  have hn' : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have hd := degree_pos hc hn'
  obtain ⟨_,_,_,hb',hx⟩ := h n hn'
  have hu (i) : n*x n i ≤ B := by
    refine (mul_le_mul_of_nonneg_left (hx i).2 hp.le).trans ?_
    rw [mul_left_comm,mul_div_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left hsmall.le hC'.le
  have hv : degree x n ≤ B :=
    hsmall.le.trans (le_mul_of_one_le_left (by positivity) hC)
  obtain ⟨hi,hm⟩ := tail_mean x b R hc hr hn' hB hC' hK hb' hu hv (he n)
  have hp' : 0 < fifthRoot n := by linarith [fifthRoot_ge hn']
  rw [aggregate,map_real]
  refine lt_of_le_of_lt (markov_event (R n) _ (tailControl (x n)) _ hp' hi
    (tail_nonneg _) ?_) ((div_le_div_of_nonneg_right hm hp'.le).trans_lt hε')
  intro ω hω
  change δ*Real.sqrt n < |receiverGain ω.1 - poissonGain (degree x n) (colSums ω.2)| at hω
  exact le_of_not_gt fun h' => (not_le.mpr hω)
    ((sparse_deterministic (x n) ω hn (fifthRoot_ge hn') (fifthRoot_power n)
      (fun i => (hu i).trans hb) (hv.trans hb) hd h'.le).trans hδ')

/-- The full-square coupling gives the likelihood approximation at small degrees. See `eq:independent`. -/
theorem sparseEstimate (x : Odds) (b : ℕ → ℝ) (R : CellRows) [∀ n, IsProbabilityMeasure (R n)]
    (hc : comparable x b) (hr : cellBounds x b R) :
    couplingEstimate x (aggregate R) := by
  intro δ hδ ε hε
  exact ⟨1,zero_lt_one,(sparse_uniform x b R hc hr δ hδ ε hε).mono
    fun _ h hsmall _ => h hsmall⟩

end ReceiverTest
