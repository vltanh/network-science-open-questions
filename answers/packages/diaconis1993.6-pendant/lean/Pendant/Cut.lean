module

public import Pendant.Count

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- Only exchanges across the neighborhood of the extra site contribute to its occupation energy. See `lem:cut`. -/
theorem cutValue {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ) :
    sliceEnergy H k (indicator V) = H.card*((Fintype.card V - 1).choose k : ℝ) := by
  simp [sliceEnergy,internal,indicator,exits,card_erase_of_mem]

/-- The exclusion gap is bounded above by the degree of the extra site divided by a product. See `thm:slow`. -/
theorem slowExclusion {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (b : ℝ) (hb : 0 ≤ b)
    (hg : Controls (sliceMass H k) (sliceEnergy H k) b) :
    b * k * (Fintype.card V - 1 : ℝ) ≤ H.card := by
  obtain ⟨c,hc⟩ := hg (indicator V)
  rw [cutValue] at hc
  have hd := mul_le_mul_of_nonneg_left (massBound H k hk c) hb
  have hp : (0:ℝ) < (Fintype.card V - 1).choose k :=
    by exact_mod_cast Nat.choose_pos (show k ≤ Fintype.card V - 1 by omega)
  apply le_of_mul_le_mul_right _ hp
  exact le_trans (le_of_eq (by ring)) (hd.trans hc)

end Pendant
