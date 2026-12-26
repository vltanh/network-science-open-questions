module

public import SphereContributions.Cycles

/-! Positive contributions and the ratio limit throughout the feasible range. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m : ℕ}

theorem integral_pos {H : Graph n} (hh : hits (cuts n) H) : 0 < integral H := by
  have hs : tile (1/2) (0 : Lattice n) ⊆ region H 1 := by
    intro x hx e _
    have h (k : Fin 3) : |delta x e k| ≤ 1/2 := by
      have b := delta_tile (by norm_num : (0 : ℝ) < 1/2) hx e k
      have hh' (i : Vertex n) : coord (point (1/2) (0 : Lattice n)) i k = 0 := by
        cases i using Fin.cases <;> simp [point]
      simpa only [delta, hh', sub_self, sub_zero] using b
    calc
      _ ≤ ∑ _ : Fin 3, (1/2 : ℝ)^2 := sum_le_sum fun k _ => by
        nlinarith [h k, abs_nonneg (delta x e k), sq_abs (delta x e k)]
      _ < _ := by norm_num
  have b := measureReal_mono hs (region_finite hh zero_lt_one)
  rw [tile_volume (by norm_num)] at b
  exact lt_of_lt_of_le (by positivity) b

theorem contribution_pos (hn : 2 ≤ n) (hm : n+1 ≤ m) (hN : m ≤ (n+1).choose 2) :
    0 < contribution n m := by
  have hp : 0 < n := by omega
  have hV : 0 < V := by unfold V; positivity
  apply mul_pos (show 0 < factor n by unfold factor; positivity)
  exact sum_pos (fun H h => integral_pos (mem_filter.mp h).2) (stars_nonempty hn hm hN)

/-- A finite relative equivalent for every feasible edge sequence. -/
theorem relative_limit (m : ℕ → ℕ)
    (hm : ∀ n, 2 ≤ n → n+1 ≤ m n ∧ m n ≤ (n+1).choose 2) :
    Filter.Tendsto (fun n => meshSum n (m n) (spacing n) / contribution n (m n))
      Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun n =>
        (meshSum n (m n) (spacing n) - contribution n (m n)) / contribution n (m n) + 1)
        Filter.atTop (nhds 1) := by
    simpa using (mesh_relative m).add (tendsto_const_nhds (x := (1 : ℝ)))
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hp := contribution_pos hn (hm n hn).1 (hm n hn).2
  rw [sub_div, div_self hp.ne', sub_add_cancel]

end

end SphereContributions
