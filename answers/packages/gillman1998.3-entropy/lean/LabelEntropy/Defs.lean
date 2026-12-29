module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LabelEntropy

def width (L : ℝ) (j : ℕ) : ℝ := L * 2 ^ j

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def pooled (s : ℕ → I → E) (L : ℝ) (j : ℕ) : E :=
  (width L j)⁻¹ • ∑ i, s j i

def discrepancy (s : ℕ → I → E) (σ : ℕ → Equiv.Perm I) (j : ℕ) : E :=
  ∑ i, (s j i + s j (σ j i) - s (j+1) i)

end LabelEntropy
-- END SHARED DEFINITIONS
