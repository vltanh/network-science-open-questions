module

public import GreedyPeel.Budget

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GreedyPeel



private theorem capValue (k D : ℕ) :
    (∑ i ∈ range k, min (i : ℝ) D) =
      (k : ℝ)*(min k D : ℕ)-(min k D : ℕ)*(↑(min k D : ℕ)+1 : ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    rcases le_or_gt D k with h | h
    · rw [min_eq_right h,min_eq_right (Nat.le_succ_of_le h),
        min_eq_right (show (D : ℝ) ≤ k by exact_mod_cast h),Nat.cast_succ]
      ring
    · rw [min_eq_left h.le,min_eq_left (show k+1 ≤ D from h),
        min_eq_left (show (k : ℝ) ≤ D by exact_mod_cast h.le),Nat.cast_succ]
      ring

/-- A degree cap yields the path power bound on ordered edge contributions. See `lem:cap`. -/
theorem cap (k D : ℕ) (a : ℕ → ℝ) (ha : ∀ i < k, a i ≤ min (i : ℝ) D)
    (hD : D ≤ k) :
    let v := (k : ℝ)*D-(D : ℝ)*(D+1)/2
    (∑ i ∈ range k, min (i : ℝ) D) = v ∧ (∑ i ∈ range k, a i) ≤ v := by
  have he := capValue k D
  rw [min_eq_right hD] at he
  refine ⟨he,le_trans ?_ he.le⟩
  exact sum_le_sum fun i hi => ha i (mem_range.mp hi)

/-- Each continuous phase lies below an adjacent integer choice. See `lem:interval`. -/
theorem interval (h t b : ℝ) (hh : 1 ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let z := (h+1)*(h+2*t)/(h+t)
    gain b (h+t)/z ≤ max (gain b h/(h+1)) (gain b (h+1)/(h+2)) := by
  have hh₀ : 0 < h := by linarith
  have ht₀ : 0 ≤ 1-t := by linarith
  have hht : 0 ≤ h^2-t := by nlinarith
  have hmain : 0 ≤ t*(1-t)*(h^2-t) := by positivity
  dsimp [gain]
  rcases le_total b (h^2+3*h+1) with hb|hb
  · apply le_max_of_le_left
    have hh₁ : 0 ≤ h^2+3*h+1-b := by linarith
    field_simp
    linarith [mul_nonneg (sq_nonneg t) hh₁]
  · apply le_max_of_le_right
    have hh₁ : 0 ≤ b-(h^2+3*h+1) := by linarith
    field_simp
    linarith [mul_nonneg (show 0 ≤ h+2 by positivity) hmain,
      mul_nonneg (show 0 ≤ (1-t)*(h+(h+2)*t) by positivity) hh₁]

/-- Adjacent integer scores switch at a quadratic threshold. See `lem:threshold`. -/
theorem threshold (h b : ℝ) (hh : 1 ≤ h) :
    gain b h/(h+1) ≤ gain b (h+1)/(h+2) ↔ h^2+3*h+1 ≤ b := by
  have hh₀ : 0 < h := by linarith
  unfold gain
  field_simp
  constructor <;> intro hyp <;> linarith

end GreedyPeel
