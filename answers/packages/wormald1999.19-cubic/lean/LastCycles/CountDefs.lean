module

public import LastCycles.LimitDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN COUNT DEFINITIONS
namespace LastCycles

open LateClique

variable {V : Type} [Fintype V] {r : ℕ}

def countEvent (a : Fin r ↪ ℕ) (z : Fin r → ℕ) (G : Graph V) : Prop :=
  ∀ i, cycles (a i) G = z i

def countMass (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) : ℝ :=
  run d (V:=Fin n) (indicator (countEvent a z)) (d*n/2) emptyGraph

def countMassRegular (d n : ℕ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => indicator (countEvent a z) G * indicator (regular d) G)
    (d*n/2) emptyGraph / finish n d

def independent (μ : ℕ → ℝ) (a : Fin r ↪ ℕ) (z : Fin r → ℕ) : ℝ :=
  ∏ i, Real.exp (-μ (a i)) * μ (a i)^(z i) / (z i).factorial

/-- Polynomially weighted variation, expressed using arbitrary finite test sets. -/
def variation (s : ℕ) (T : Finset (Fin r → ℕ)) (p q : (Fin r → ℕ) → ℝ) : ℝ :=
  ∑ z ∈ T, (1 + ∑ i, (z i:ℝ))^s * |p z - q z|

end LastCycles
-- END COUNT DEFINITIONS
