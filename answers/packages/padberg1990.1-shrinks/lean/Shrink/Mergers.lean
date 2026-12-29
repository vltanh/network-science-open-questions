module

public import Shrink.Screening

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Shrink

variable {V : Type} [Fintype V]

/-- A quadratic internal capacity bound limits the size of a positive-gap block. See `lem:small`. -/
theorem smallBlock (I : Type) (B : Finset I) (d h : I → ℝ) (e g s : ℝ)
    (hg : 0 < g) (hh : ∀ i ∈ B, d i/2 - h i ≤ g*s)
    (he : s ≤ B.card → g * (B.card : ℝ)^2 ≤ e)
    (hf : 0 < gap B d h e) : (B.card : ℝ) < s := by
  by_contra! hbig
  have hs := sum_le_card_nsmul B (fun i => d i * (2:ℝ)⁻¹ - h i) (g*s)
    fun i hi => by simpa only [div_eq_mul_inv] using hh i hi
  rw [sum_sub_distrib, ← sum_mul, nsmul_eq_mul] at hs
  have hl := mul_le_mul_of_nonneg_left hbig
    (show 0 ≤ (B.card : ℝ) * g by positivity)
  unfold gap at hf
  linarith [he hbig]

/-- Merging at an eligible edge cannot increase either gap. See `lem:merge`. -/
theorem merge (I : Type) (A B : Finset I) (d h : I → ℝ) (a b c : ℝ)
    (hd : Disjoint A B) (hx : gap A d h a ≤ c) (hy : gap B d h b ≤ c) :
    gap (A ∪ B) d h (a+b+c) ≤ min (gap A d h a) (gap B d h b) := by
  unfold gap at *
  rw [sum_union hd, sum_union hd]
  apply le_min <;> linarith

/-- Eligibility persists while the distinguished node grows. See `lem:permanent`. -/
theorem permanent (I : Type) (B : Finset I) (d h k : I → ℝ) (e c : ℝ)
    (hh : ∀ i ∈ B, h i ≤ k i) (hp : gap B d h e ≤ c) : gap B d k e ≤ c := by
  unfold gap at *
  exact le_trans (sub_le_sub_left (sum_le_sum hh) _) hp

/-- A large witness is necessary when the other incident edges are small. See `lem:outside`. -/
theorem outside (a b c x y z w : ℝ)
    (ha : c+x < a) (hb : c+y < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ¬triangle a b c x y ∧ (triangle a b c z w ↔ a-z ≤ c ∧ b-w ≤ c) := by
  rw [witness a b c x y hx hy, witness a b c z w hz hw]
  have h1 : ¬a ≤ c := by linarith
  have h2 : ¬b ≤ c := by linarith
  have h3 : ¬a-x ≤ c := by linarith
  simp [h1, h2, h3]

end Shrink
