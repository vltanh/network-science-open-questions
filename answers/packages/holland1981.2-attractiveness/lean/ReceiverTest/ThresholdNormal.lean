module

public import ReceiverTest.DenseLimit
public import ReceiverTest.SparseLimit
public import ReceiverTest.PoissonVariance

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

/-- On subsequences bounded away from zero the array estimates imply the normal comparison with the Poisson center and limiting variance. See `eq:shift`. -/
theorem receiverNormal (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, a ≤ degree x (k i))
    (v : ℝ) (hv : 0 < v)
    (hvar : Tendsto (fun i => devianceVariance (degree x (k i))) atTop (𝓝 v)) :
    Tendsto (fun i => kolmogorov
      (fun t => receiverCDF (P (k i)) (k i * phi (degree x (k i)) + Real.sqrt (k i)*t))
      (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro l hl'
  have h := hk.comp hl'
  have hv' := hvar.comp hl'
  by_cases hh : ∀ᶠ j in atTop, Real.log (k (l j)) ^ 10 ≤ degree x (k (l j))
  · have h₂ := varianceLimits.2.2.comp (dense_growth h hh)
    have he : v = 2 := tendsto_nhds_unique hv' h₂
    subst v
    exact ⟨id,dense_normal hq h hh⟩
  have hf : ∃ᶠ j in atTop, degree x (k (l j)) < Real.log (k (l j)) ^ 10 := by
    simpa only [not_le] using not_eventually.mp hh
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨a,ha,ha'⟩ := hpos
  exact ⟨r,sparse_normal hc hl hs (h.comp hr) (Eventually.of_forall hr')
    ⟨a,ha,hr.eventually (hl'.eventually ha')⟩ _ hv (hv'.comp hr)⟩

end ReceiverTest
