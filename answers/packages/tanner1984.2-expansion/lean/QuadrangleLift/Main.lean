module

import Mathlib.Algebra.Field.ZMod
public import QuadrangleLift.Chart
public import QuadrangleLift.Existence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuadrangleLift

/-- At the same order and degree a lift strictly outperforms a generalized quadrangle. See `thm:separation`. -/
theorem separation :
    ∃ (E : Label (ZMod 17) → Label (ZMod 17) → Prop) (P : Mix 18 290),
      Quadrangle E 17 ∧ Beats E (lift P) 18 36 9 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨P, hr, hp, ht⟩ := existence 18 290 9 9 36 (by decide) (by decide)
    (by decide) (by decide) (by norm_num)
  have he : Quadrangle (incidence (ZMod 17)) 17 := by
    simpa only [ZMod.card] using chart (ZMod 17)
  refine ⟨incidence (ZMod 17), P, he, ?_, he.2.1, hr, ?_, hp, ht⟩
  · rw [he.1]
    norm_num [Port]
  · obtain ⟨S, hS, hg⟩ := grid (ZMod 17)
    norm_num [ZMod.card] at hS hg
    intro h
    have hh := h S (card_pos.mp (by omega)) hS.le
    omega

end QuadrangleLift
