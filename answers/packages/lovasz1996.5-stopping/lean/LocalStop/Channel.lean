module

public import LocalStop.Acceptance

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LocalStop

variable {V : Type}

/-- Correction through a noisy channel with a known bound on the diagonal. See `thm:channel`. -/
theorem channel (V : Type) [Fintype V] (M : V → V → ℝ) (f G : V → ℝ)
    (hm : ∀ x y, 0 ≤ M x y) (hs : ∀ x, ∑ y, M x y = 1)
    (hd : ∀ x, 7/8 ≤ M x x) (hf : ∀ x, 1/4 ≤ f x ∧ f x ≤ 3/4)
    (hg : ∀ x, G x = 6/7 * centered (f x) - 1/7 * ∑ y, rest M x y * G y)
    (x : V) :
    (∀ y, 0 ≤ rest M x y) ∧ (∑ y, rest M x y = 1) ∧
    |centered (f x)| ≤ 1/2 ∧ ∑ y, M x y * (1/2 + G y) = f x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    by_cases h : x=y
    · subst y
      simp only [rest, ite_true]
      linarith [hd x]
    · simp only [rest, ite_eq_right h, sub_zero]
      exact mul_nonneg (by norm_num) (hm x y)
  · simp [rest, sum_sub_distrib, ← mul_sum, hs]
    norm_num
  · unfold centered
    have b := hf x
    rw [abs_le, show (1:ℝ)-2*(1/8) = 3/4 by norm_num, div_div_eq_mul_div]
    constructor <;> linarith
  · have h := hg x
    have help : (∑ y, rest M x y * G y) = 8 * (∑ y, M x y * G y) - 7 * G x := by
      simp [rest, sub_mul, sum_sub_distrib, mul_assoc, mul_sum, ite_mul]
    rw [help] at h
    unfold centered at h
    rw [show (1:ℝ)-2*(1/8) = 3/4 by norm_num, div_div_eq_mul_div] at h
    simp only [mul_add, sum_add_distrib, ← sum_mul, hs]
    linarith

/-- A decayed side mode and an entrywise remainder bound give uniform minorization. See `lem:modes`. -/
theorem twoModes (N a c r : ℝ) (hn : 0 < N) (ha : |a| ≤ 1/4)
    (hr : |r| ≤ 1/(4*N)) (hc : c = (1+a)/N + r) : 1/(2*N) ≤ c := by
  have h : 0 < 4*N := by positivity
  have a' := (abs_le.mp ha).1
  have r' := (abs_le.mp hr).1
  have b : -1/4 ≤ r*N := by
    rw [neg_div, neg_le]
    rw [neg_le] at r'
    rw [le_div_iff₀ h] at r'
    linarith
  rw [hc]
  field_simp
  linarith

end LocalStop
