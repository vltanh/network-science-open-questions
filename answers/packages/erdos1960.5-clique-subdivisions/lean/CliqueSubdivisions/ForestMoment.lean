module

public import CliqueSubdivisions.ForestTailSum

/-! Control both tails of the surplus in the central range by exponential
moments. Sum the coarser bound outside that range over all possible edge counts. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity

variable {n : ℕ} {w z h C : ℝ}

def centered (w z : ℝ) (S : EdgeSet n) := Central z (radius w (size S))

def exponent (z h : ℝ) (S : EdgeSet n) :=
  deviation n (size S) z + h*(coreSurplus S - meanSurplus n z)

def marked (w z h : ℝ) (S : EdgeSet n) :=
  if centered w z S then independent (w/(1+w)) S * exp (exponent z h S) else 0

def remoteError (n : ℕ) (z : ℝ) :=
  ((n.choose 2:ℝ)+1)*(18*exp 3*√n * exp (-(n*z^3/32768)))

lemma sum_by_size (n : ℕ) (f : EdgeSet n → ℝ) :
    ∑ S, f S = ∑ m ∈ range (n.choose 2+1), ∑ S with size S = m, f S := by
  have hl (S : EdgeSet n) (_ : S ∈ univ) : size S ∈ range (n.choose 2+1) := by
    rw [mem_range]
    exact Nat.lt_succ_of_le (by
      simpa [size] using (card_le_univ (within (verts S) S)))
  exact (sum_fiberwise_of_maps_to hl f).symm

lemma remote_prob (hz : Small z) (hn : 0 < n) (hw : 0 < w) (hc : parameter z = n*w) :
    prob (independent (w/(1+w))) (fun S : EdgeSet n => ¬centered w z S) ≤ remoteError n z := by
  unfold prob remoteError
  rw [sum_by_size,← Nat.cast_one (R := ℝ),← Nat.cast_add,
    ← card_range (n.choose 2+1), ← nsmul_eq_mul,← sum_const,card_range,Nat.cast_one]
  apply sum_le_sum
  intro m _
  by_cases hx : Central z (radius w m)
  · rw [sum_eq_zero]
    · positivity
    intro S hS
    exact ite_eq_right (not_not.mpr (by rw [centered,(mem_filter.mp hS).2];exact hx))
  refine (le_of_eq ?_).trans (remote_estimate hz hn hw hc hx)
  rw [strip,← sum_filter]
  apply sum_congr rfl
  intro S hS
  have hh : ¬centered w z S := by rw [centered,(mem_filter.mp hS).2];exact hx
  simp [hh,tilted]

lemma aggregate_moment (hz : Small z) (hn : 0 < n) (hw : 0 < w) (hc : parameter z = n*w)
    (hg : 1 ≤ n*z^3) (hh : |h| ≤ 1) (hsmall : n*z^3*h^2 ≤ 1) :
    (∑ S : EdgeSet n, marked w z h S) ≤ momentCap*12 := by
  rw [sum_by_size]
  have hd : 0 < √(n*z) := sqrt_pos_of_pos (mul_pos (by positivity) hz.pos)
  have hp := cap_pos
  calc
    _ ≤ ∑ m ∈ range (n.choose 2+1), momentCap / √(n*z) * exp (-deviation n m z) := by
      apply sum_le_sum
      intro m _
      by_cases hx : Central z (radius w m)
      · refine (le_of_eq ?_).trans (central_estimate hz hn hw hc hg hx hh hsmall)
        rw [strip,← sum_filter,sum_mul]
        apply sum_congr rfl
        intro S hS
        rw [marked,centered,(mem_filter.mp hS).2,ite_eq_left hx,tilted,mul_assoc,← exp_add,
          exponent,(mem_filter.mp hS).2]
        congr 2
        ring
      rw [sum_eq_zero]
      · positivity
      intro S hS
      rw [marked,centered,(mem_filter.mp hS).2,ite_eq_right hx]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (deviation_sum hz hw hc hg _) (by positivity)).trans_eq
        (by field_simp)

end

end CliqueSubdivisions.Forest
