module

public import CliqueSubdivisions.BareRegularDefs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Histogram

variable {n : ℕ} {z : ℝ}

private lemma mean_error (n : ℕ) (hz : Forest.Small z) :
    0 ≤ (n:ℝ)*poissonAtom z 2 - (meanSize n z - meanSurplus n z) ∧
    (n:ℝ)*poissonAtom z 2 - (meanSize n z - meanSurplus n z) ≤
      meanSurplus n z - n*poissonAtom z 3 ∧
    meanSurplus n z - n*poissonAtom z 3 ≤ 4*n*z^4 := by
  have hz₀ := hz.pos
  obtain ⟨h₁,h₂⟩ := high_means n z
  have hp := degree_nonneg n hz₀
  refine ⟨h₁.nonneg (fun i => mul_nonneg (by positivity) (hp i)), ?_, ?_⟩
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (by linarith) (hp i)) h₁ h₂
  have hg : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  refine le_trans (hasSum_le ?_ h₂ (hg.mul_left (2*n*z^4))) (by ring_nf; rfl)
  intro i
  have hb : degreeRates n z i ≤ n * z^4 * z^i := exact_bound n hz₀ ⟨i, Nat.lt_succ_self _⟩
  refine (mul_le_mul (linear_bound i) hb (hp i) (by positivity)).trans ?_
  calc
    _ = 2*n*z^4 * (2*z)^i := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hz.small]) _) (by positivity)

lemma regular_means (n : ℕ) (hz : Forest.Small z) :
    (n:ℝ)*z^2/2 - n*z^3/2 ≤ meanSize n z ∧
    meanSize n z ≤ n*z^2/2 + n*z^3/2 ∧
    n*z^3/6 - n*z^4/6 ≤ meanSurplus n z ∧
    meanSurplus n z ≤ n*z^3/6 + 4*n*z^4 := by
  obtain ⟨h₁,h₂,h₃⟩ := mean_error n hz
  have hz₀ := hz.pos
  have h₄ := Real.one_sub_le_exp_neg z
  have h₅ := Real.exp_le_one_iff.mpr (by linarith only [hz₀] : -z ≤ 0)
  have h₂l := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (n:ℝ)*z^2 by positivity)
  have h₂u := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (n:ℝ)*z^2 by positivity)
  have h₃l := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (n:ℝ)*z^3 by positivity)
  have h₃u := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (n:ℝ)*z^3 by positivity)
  have ha : 0 ≤ (n:ℝ)*poissonAtom z 3 := mul_nonneg (Nat.cast_nonneg _) (atom_nonneg hz₀.le _)
  norm_num [poissonAtom] at h₁ h₂ h₃ ha
  have hb := (Forest.mean_sizes hz n).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h₂, h₂l, ha]
  · linarith only [h₁, h₂u, hb]
  · linarith only [h₁, h₂, h₃l]
  · linarith only [h₃, h₃u]

end Bare
end CliqueSubdivisions
