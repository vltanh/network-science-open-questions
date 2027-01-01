module

public import CliqueSubdivisions.FreeBorel
public import CliqueSubdivisions.ForestStirling

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Free

private lemma borel_scale_lower (t : ℕ) :
    1 ≤ 3 * (t+1:ℝ) * √(t+1:ℝ) * borel 1 t 1 := by
  have h := factorial_upper (Nat.succ_pos t)
  rw [Nat.factorial_succ, pow_succ] at h
  push_cast at h
  rw [borel_atom (by norm_num : 0 < 1), poissonAtom]
  push_cast
  rw [mul_one, add_comm (1:ℝ) t]
  field_simp
  exact le_of_mul_le_mul_left (by convert h using 1; ring) (show (0:ℝ) < t+1 by positivity)

private lemma cutoff_scale {n t : ℕ} (ht : t < ⌊(n:ℝ)^(2/3:ℝ)/4⌋₊) :
    6 * (t+1:ℝ) * √(t+1:ℝ) ≤ n := by
  have hu : (t:ℝ)+1 ≤ (n:ℝ)^(2/3:ℝ)/4 :=
    le_trans (by exact_mod_cast ht) (Nat.floor_le (by positivity))
  have hv := pow_le_pow_left₀ (show (0:ℝ) ≤ t+1 by positivity) hu 3
  rw [div_pow,← rpow_mul_natCast (Nat.cast_nonneg n), show (2/3:ℝ) * ↑(3:ℕ) = 2 by norm_num,
    rpow_two] at hv
  apply le_of_sq_le_sq _ (Nat.cast_nonneg n)
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith only [hv, sq_nonneg (n:ℝ)]

/-- Local mass bound uniform in the number of vertices of the free forest. -/
theorem free_local_four {n : ℕ} {w : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hu : n*w ≤ 2) (b : ℕ) :
    freeTerm w (arg w 1) b * Real.exp (-pure w 1) ≤ 4 / ((n:ℝ) ^ (2/3 : ℝ)) := by
  let K := ⌊(n:ℝ)^(2/3:ℝ)/4⌋₊
  have hk (t) (ht : t < K) : 1 ≤ treeRate w t := by
    have hs := cutoff_scale (n := n) ht
    have h := (mul_le_mul_of_nonneg_right hs hw.le).trans hu
    rw [treeRate,le_div_iff₀ hw, one_mul]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3 * (t+1:ℝ) * √(t+1:ℝ) by positivity)
    linarith only [h,borel_scale_lower t]
  refine (bound_at_cutoff hw hk b).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hK : (n:ℝ)^(2/3:ℝ)/4 < (K:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hK]

theorem free_local :
    ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ) (w : ℝ), 0 < n → 0 < w → 1 ≤ n*w → n*w ≤ 2 →
      freeTerm w (arg w 1) b * Real.exp (-pure w 1) ≤ C / ((n:ℝ) ^ (2/3 : ℝ)) := by
  exact ⟨4, by norm_num, fun _ b _ hn hw _ hu => free_local_four hn hw hu b⟩

end

end CliqueSubdivisions.Forest
