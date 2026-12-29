module

public import LateClique.RankMedian
public import LateClique.TimedTransfer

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
  have h := (timing_difference hd j).add (marked_rank_limit hd j)
  simpa only [sub_add_cancel,zero_add] using h

/-- The conditional cubic probabilities that locate the median.
See `cor:median`. -/
theorem cubicMedian :
    ∃ C : ℝ, Filter.Tendsto (fun n => conditional n 3 * (Real.log n)^8)
        (evenOrders 3) (nhds C) ∧
      rankCDF (fullSet 4) 0 = 16 / C ∧
      21531 / 10^5 < rankCDF (fullSet 4) 0 ∧ rankCDF (fullSet 4) 0 < 21532 / 10^5 ∧
      46362 / 10^5 < rankCDF (fullSet 4) 2 ∧ rankCDF (fullSet 4) 2 < 46363 / 10^5 ∧
      53754 / 10^5 < rankCDF (fullSet 4) 3 ∧ rankCDF (fullSet 4) 3 < 53755 / 10^5 := by
  obtain ⟨L,hL,_,_,ht⟩ := cubicConstant
  obtain ⟨h0,h0'⟩ := Cubic.rank_interval 0 21531 21532 (by decide +kernel) (by decide +kernel)
  obtain ⟨h2,h2'⟩ := Cubic.rank_interval 2 46362 46363 (by decide +kernel) (by decide +kernel)
  obtain ⟨h3,h3'⟩ := Cubic.rank_interval 3 53754 53755 (by decide +kernel) (by decide +kernel)
  exact ⟨_,ht,Cubic.rank_zero hL,h0,h0',h2,h2',h3,h3'⟩

end LateClique
