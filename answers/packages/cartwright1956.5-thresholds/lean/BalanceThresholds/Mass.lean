module

public import BalanceThresholds.Fundamental

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E : Type} [DecidableEq E] {active : Finset E} {block : E → Finset E}
  {d e : E} {k : ℕ}

theorem load_pos (hd : d ∈ active) (he : e ∈ block d) : 0 < load active block e :=
  card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, he⟩⟩

theorem mass_nonneg {I : Type} (active : Finset I) (block : I → Finset E) (d : I) :
    0 ≤ mass active block d := div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Reciprocal loads satisfy the capacity constraint. See `lem:mass`. -/
theorem mass_capacity {I : Type} (active : Finset I) (block : I → Finset E) (e : E) :
    (∑ d ∈ active, if e ∈ block d then mass active block d else 0) ≤ 1 := by
  rw [← sum_filter]
  by_cases pos : 0 < load active block e
  · have h : (0 : ℝ) < load active block e := Nat.cast_pos.mpr pos
    refine le_trans (sum_le_card_nsmul _ _ (1 / (load active block e : ℝ)) ?_) ?_
    · intro d hd
      exact one_div_le_one_div_of_le h (Nat.cast_le.mpr (le_sup (mem_filter.mp hd).2))
    · rw [nsmul_eq_mul, ← load, one_div, mul_inv_cancel₀ h.ne']
  · have no : (active.filter fun d => e ∈ block d) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
    rw [no, sum_empty]
    exact zero_le_one

/-- If every used edge has load at most k, the mass pays for each block
    up to the same factor. See `lem:pay`. -/
theorem mass_pays (hd : d ∈ active) (self : d ∈ block d)
    (cap : ∀ f ∈ block d, load active block f ≤ k) :
    1 ≤ (k : ℝ) * mass active block d := by
  have pos : (0 : ℝ) < ↑((block d).sup (load active block)) :=
    Nat.cast_pos.mpr ((load_pos hd self).trans_le (le_sup self))
  unfold mass
  rw [← mul_div_assoc, mul_one, le_div_iff₀ pos, one_mul]
  exact Nat.cast_le.mpr (Finset.sup_le cap)

end BalanceThresholds
