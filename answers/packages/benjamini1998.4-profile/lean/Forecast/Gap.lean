module

public import Forecast.Blocks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Forecast

variable {V : Type} [Fintype V]

private lemma both {a b c d : ℝ} :
    max (a+c) (b+d) ≤ max a b + max c d ∧
    max (a+d) (b+c) ≤ max a b + max c d := by
  constructor <;> apply max_le <;> exact add_le_add (by simp) (by simp)

/-- Separated pairs incur a loss in the expected maximum. See `lem:gap`. -/
theorem maxGap (f a b c d : ℝ) :
    f/8 * separated f a b * separated f c d ≤ max a b + max c d - paired a b c d := by
  obtain ⟨h₁,h₂⟩ := both (a := a) (b := b) (c := c) (d := d)
  unfold separated paired
  split_ifs with h k k
  · have ma := le_max_left a b
    have mb := le_max_right a b
    have mc := le_max_left c d
    have md := le_max_right c d
    rcases le_abs.mp h with h | h <;> rcases le_abs.mp k with k | k
    · have s : max (a+d) (b+c) ≤ max a b + max c d - f/4 := by
        apply max_le <;> linarith
      linarith
    · have s : max (a+c) (b+d) ≤ max a b + max c d - f/4 := by
        apply max_le <;> linarith
      linarith
    · have s : max (a+c) (b+d) ≤ max a b + max c d - f/4 := by
        apply max_le <;> linarith
      linarith
    · have s : max (a+d) (b+c) ≤ max a b + max c d - f/4 := by
        apply max_le <;> linarith
      linarith
  all_goals linarith

private lemma weighted {I : Type} [Fintype I] (w z : I → ℝ) (hn : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j * (z i + z j) = 2 * ∑ i, w i * z i := by
  have h (i j : I) : w i * w j * (z i + z j) =
      (w i * z i) * w j + w i * (w j * z j) := by ring
  simp_rw [h, sum_add_distrib, ← mul_sum, hn, mul_one]
  rw [← sum_mul,hn,one_mul,two_mul]

/-- Averaging symmetric pairs lowers the potential by the separation cost. See `lem:pair`. -/
theorem pairCost (I : Type) [Fintype I] (w x y : I → ℝ) (f : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : 0 ≤ f)
    (hs : 1/2 ≤ ∑ i, w i * separated f (x i) (y i)) :
    f ≤ 32 * (before w x y - afterPair w x y) := by
  let a (i : I) := w i * separated f (x i) (y i)
  have key : f/8 * (∑ i, a i)^2 ≤ before w x y - afterPair w x y := by
    unfold before afterPair
    rw [←weighted w (fun i => max (x i) (y i)) hn,←sum_sub_distrib,sq,
      ← mul_assoc, mul_sum]
    apply sum_le_sum
    intro i _
    rw [←sum_sub_distrib,mul_sum,sum_mul]
    apply sum_le_sum
    intro j _
    convert mul_le_mul_of_nonneg_left (maxGap f (x i) (y i) (x j) (y j))
      (mul_nonneg (hw i) (hw j)) using 1 <;> try unfold a
    all_goals ring
  change 1/2 ≤ ∑ i, a i at hs
  have h : (1/2:ℝ)^2 ≤ (∑ i, a i)^2 := by gcongr
  linarith [mul_le_mul_of_nonneg_left h hf]

end Forecast
