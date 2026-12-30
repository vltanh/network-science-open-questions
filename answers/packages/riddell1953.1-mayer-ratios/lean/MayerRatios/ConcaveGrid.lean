module

public import MayerRatios.ConcaveMax
public import MayerRatios.ConcaveSplit
public import MayerRatios.ConcaveBlock

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
/-- The discrete Fourier comparison by localization on one complex level set. -/
theorem finiteWave : GridComparison := by
  intro n w hw y v hy hp hl hu
  obtain ⟨a,ha,he,hn,hm⟩ := extremal hw hy hp v
  exact hn.trans ((blockWave ((splitWeights ha y).resolve_right hm) hy hp hl hu).trans_eq
    (congrArg norm he))

end
end MayerRatios.Concave
