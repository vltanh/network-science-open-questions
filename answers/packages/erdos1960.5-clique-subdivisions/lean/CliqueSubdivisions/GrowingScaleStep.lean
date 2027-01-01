module

public import CliqueSubdivisions.GrowingScaleDefs
public import CliqueSubdivisions.GrowingPowers

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Pivot Forest Bare

lemma stepZ_mul {n : ℕ} (hn : 0 < n) (D m : ℕ) :
    stepZ n m * factorD D n = 2 * rescaled n D m := by
  have hp : (0:ℝ) < n := by positivity
  have hf := factor_pos hn D
  rw [stepZ,rescaled,width,Real.rpow_sub hp,Real.rpow_one]
  change _ = 2 * ((2*(m:ℝ)-n)/(n/factorD D n))
  field_simp

lemma stepZ_range {n D : ℕ} {α : ℝ} (hn : 0 < n) {m : Fin (n.choose 2)}
    (hm : m ∈ steps n D (start D α n) (finish D α n)) :
    saddle D (-α) n < stepZ n (m.val+1) ∧ stepZ n (m.val+1) ≤ saddle D (3*α/2) n := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hm).2
  rw [start] at h₁
  rw [finish] at h₂
  rw [←mul_lt_mul_iff_left₀ (factor_pos hn D),←mul_le_mul_iff_left₀ (factor_pos hn D),
    tilt hn,tilt hn,stepZ_mul hn]
  exact ⟨by gcongr,by gcongr⟩

end CliqueSubdivisions.GrowingPivot.Bracket
