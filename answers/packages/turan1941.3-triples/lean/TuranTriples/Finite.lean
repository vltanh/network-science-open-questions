module

public import TuranTriples.Profiles

@[expose] public section

namespace TuranTriples

open Finset

/-- Finite refinement at even orders. -/
theorem even_bonus (t : ℕ) (ht : 2105000 ≤ t) :
    Bonus t 0 (let b : ℤ := (t / 2105000 : ℕ)
               b^2 * (4190554*b - 4187996)) := by
  let b : ℤ := (t / 2105000 : ℕ)
  obtain ⟨hb,hl,hu⟩ : 1 ≤ b ∧ 2105000*b ≤ t ∧ (t:ℤ) < 2*2105000*b :=
    scale_bound (by decide) ht
  obtain ⟨c,hc,hC,ha,hA⟩ := groups_exist (t-b*1349) (b*3349) 628 1256
    (by omega) (by omega) (by omega)
  apply Plan.bound (evenPlan t b c)
  · simp only [evenPlan,grouped,Plan.valid]
    omega
  · exact grouped_size _ _ _ _ _ _ _ _ _ _ _ _
  · rw [Nat.cast_zero, even_score]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by omega))

/-- Finite refinement on the initial interval of odd orders. -/
theorem odd_interval (t : ℕ) (ht : 2500000 ≤ t) (hu : t < 3500000) :
    Bonus t 1 ((t : ℤ) - 2490950) := by
  obtain ⟨c,hc,hC,ha,hA⟩ := groups_exist (t-1803) 4469 559 782
    (by decide) (by omega) (by omega)
  apply Plan.bound (shortPlan t c)
  · simp only [shortPlan,grouped,Plan.valid]
    omega
  · exact grouped_size _ _ _ _ _ _ _ _ _ _ _ _
  · rw [Nat.cast_one, short_score]
    omega

theorem first_range {t b c : ℤ} (hb : 1 ≤ b) (hu : t < 7000000*b)
    (hA : t-b*2134-c*(b*5283) < b*5283) :
    1528808*b^3 ≤ (oddPlan t b c 1).estimate t 1 := by
  rw [odd_score₁]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (by omega))
  have hb₂ : b ≤ b^2 := by nlinarith
  have hs : -6*b^2+4*b-1 ≤ 0 := by linarith
  have h := mul_le_mul_of_nonpos_right hu.le hs
  nlinarith only [h,hb,hb₂]

theorem second_range {t b c : ℤ} (hb : 1 ≤ b) (hl : 3500000*b ≤ t) (hu : t < 7000000*b)
    (hA : t-b*2134-c*(b*5283) < b*5283) :
    1528808*b^3 ≤ (oddPlan t b c 2).estimate t 1 := by
  rw [odd_score₂]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (by omega))
  by_cases he : b = 1
  · subst b
    omega
  have hb' : 2 ≤ b := by omega
  have hb₂ : 2*b ≤ b^2 := by nlinarith
  have hs : -2*b^2+4*b-1 ≤ 0 := by linarith
  have h := mul_le_mul_of_nonpos_right hu.le hs
  nlinarith only [h,hb,hb₂,show 0 ≤ b^3 by positivity]

/-- Finite refinement on the remaining odd orders. -/
theorem odd_bonus (t : ℕ) (ht : 3500000 ≤ t) :
    Bonus t 1 (1528808 * ((t / 3500000 : ℕ) : ℤ)^3) := by
  let b : ℤ := (t / 3500000 : ℕ)
  obtain ⟨hb,hl,hu⟩ : 1 ≤ b ∧ 3500000*b ≤ t ∧ (t:ℤ) < 2*3500000*b :=
    scale_bound (by decide) ht
  obtain ⟨c,hc,hC,ha,hA⟩ := groups_exist (t-b*2134) (b*5283) 662 1324
    (by omega) (by omega) (by omega)
  by_cases h : 993 ≤ c
  · apply Plan.bound (oddPlan t b c 1)
    · simp only [oddPlan,grouped,Plan.valid]
      omega
    · exact grouped_size _ _ _ _ _ _ _ _ _ _ _ _
    · exact first_range hb hu hA
  · apply Plan.bound (oddPlan t b c 2)
    · simp only [oddPlan,grouped,Plan.valid]
      omega
    · exact grouped_size _ _ _ _ _ _ _ _ _ _ _ _
    · exact second_range hb hl hu hA

end TuranTriples
