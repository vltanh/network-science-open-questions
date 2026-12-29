module

public import LabelShift.Diagram

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelShift

variable {V : Type}

open Module

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem meet (U W Y : Submodule ℝ V)
    (h : 2 * finrank ℝ V < finrank ℝ U + finrank ℝ W + finrank ℝ Y) :
    ∃ x, x ∈ U ∧ x ∈ W ∧ x ∈ Y ∧ x ≠ 0 := by
  have h₁ := U.finrank_sup_add_finrank_inf_eq W
  have h₂ := (U ⊓ W).finrank_sup_add_finrank_inf_eq Y
  have h₃ := (U ⊔ W).finrank_le
  have h₄ := ((U ⊓ W) ⊔ Y).finrank_le
  have h₅ : U ⊓ W ⊓ Y ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at h₂
    omega
  obtain ⟨x, ⟨⟨hx, hy⟩, hz⟩, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₅
  exact ⟨x, hx, hy, hz, hn⟩

end LabelShift
