module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def bridge (P : V → V → ℝ) (σ : V → V) : ℕ → Finset V → V → V → ℝ
  | 0, F, u, v => if u ∉ F ∧ u = v then 1 else 0
  | n+1, F, u, v => if u ∈ F then 0 else
      ∑ w, P u (σ w) * bridge P σ n (insert u (insert (σ u) F)) w v

end SpectralMatching
