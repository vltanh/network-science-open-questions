module

public import CliqueSubdivisions.Forest

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

lemma probAt_mem (n : ℕ) (z : ℝ) : Forest.probAt n z ∈ Set.Icc (0:ℝ) 1 := by
  unfold Forest.probAt
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hd : (n:ℝ)*(1-Real.exp (-z)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith)))
    exact ⟨div_nonneg_of_nonpos hz.le (by linarith),
      (div_le_iff_of_neg (by linarith)).mpr (by linarith)⟩
  · simp
  have hd := mul_nonneg (Nat.cast_nonneg n) (Forest.denom_pos hz).le
  exact ⟨div_nonneg hz.le (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma probAt_bounds {n : ℕ} {z : ℝ} (hn : 0 < n) (hz : 0 < z) (hz' : z ≤ 1/2) :
    z/2 - 4/n ≤ n * Forest.probAt n z - 1 ∧
      n * Forest.probAt n z - 1 ≤ z/2 + z^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := Forest.parameter_pos hz
  have hp' := Forest.parameter_upper hz
  have hup : Forest.parameter z ≤ 2 := by nlinarith
  have hl := Forest.parameter_lower hz (by linarith)
  have he : Forest.parameter z - n * Forest.probAt n z =
      (Forest.parameter z)^2 / (n + Forest.parameter z) := by
    rw [Forest.prob_at hn hz]
    field_simp
    ring
  have hb : (Forest.parameter z)^2 / (n + Forest.parameter z) ≤ 4/n :=
    div_le_div₀ (by norm_num) (by nlinarith) hn' (by linarith)
  have h₀ : 0 ≤ (Forest.parameter z)^2 / (n + Forest.parameter z) := by positivity
  constructor <;> linarith

lemma histogram_limit (z : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 < z n)
    (hz : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3 / Real.log n) atTop atTop) :
    Tendsto (fun n => variation (graphMass (n := n) (independent (Forest.probAt n (z n))))
      (poissonSequence (degreeRates n (z n)))) atTop (𝓝 0) := by
  let w (n : ℕ) : EdgeSet n → ℝ := independent (Forest.probAt n (z n))
  have h₀ (n : ℕ) (S : EdgeSet n) : 0 ≤ w n S :=
    independent_nonneg (probAt_mem _ _).1 (probAt_mem _ _).2 S
  have h₁ (n : ℕ) : ∑ S, w n S = 1 := independent_sum _ _
  have he (n : ℕ) (S T : EdgeSet n) (h : S.card = T.card) : w n S = w n T := by
    simp only [w, independent, h]
  have ht : TightProfiles w z := core_concentration z hpos hz hg
  have hlarge := Forest.grows hg
  exact core_histogram_limit w z h₀ h₁ hpos hz hlarge ht
    (simplicity_of_tightness w z h₀ h₁ he hpos hz hlarge ht)

end Growth

end CliqueSubdivisions
