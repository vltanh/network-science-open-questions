module

public import LateClique.TimingDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

/-- The first rank of a clique component under the disconnection conditioning.
See `main:timing`. -/
theorem cliqueTiming (d : ℕ) (hd : 3 ≤ d) (j : ℕ) :
    Filter.Tendsto (fun m => timing d m j) (evenOrders d)
      (nhds (rankCDF (fullSet (d+1)) j)) := by
  sorry

/-- The conditional cubic probabilities that locate the median.
See `cor:median`. -/
theorem cubicMedian :
    ∃ C : ℝ, Filter.Tendsto (fun n => conditional n 3 * (Real.log n)^8)
        (evenOrders 3) (nhds C) ∧
      rankCDF (fullSet 4) 0 = 16 / C ∧
      21531 / 10^5 < rankCDF (fullSet 4) 0 ∧ rankCDF (fullSet 4) 0 < 21532 / 10^5 ∧
      46362 / 10^5 < rankCDF (fullSet 4) 2 ∧ rankCDF (fullSet 4) 2 < 46363 / 10^5 ∧
      53754 / 10^5 < rankCDF (fullSet 4) 3 ∧ rankCDF (fullSet 4) 3 < 53755 / 10^5 := by
  sorry

end LateClique
