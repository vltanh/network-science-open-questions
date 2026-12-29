module

public import StarGap.Second

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V : Type}

private theorem steps (P : ℕ → ℝ) (n : ℕ) (h : ∀ l < n, P (l+1) ≤ P l) :
    P n ≤ P 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (h n (Nat.lt_succ_self _)).trans
      (ih fun l hl => h l (hl.trans (Nat.lt_succ_self _)))

/-- A uniform bound on intersection moments forces a base crossing probability. See `thm:threshold`. -/
theorem threshold {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (A : Finset Ω) (C : ℝ) (P : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j)
    (ha : ∀ x ∉ A, ∀ i, Y i x = 0) (hc : 0 < C)
    (hc' : ∑ i, ∑ j, μ i * μ j * K i j ≤ C)
    (hp : ∑ x ∈ A, w x = P n) (hs : ∀ l < n, P (l+1) ≤ P l) :
    1 ≤ C * P 0 := by
  obtain ⟨he, he'⟩ := mixture w μ Y K hμ hn hy hk
  have hzero : ∀ x ∉ A, mix μ Y x = 0 := by
    intro x hx
    simp [mix, ha x hx]
  have h₁ : ∑ x ∈ A, w x * mix μ Y x = 1 := by
    rw [sum_subset (subset_univ A) (fun x _ hx => by simp [hzero x hx])]
    exact he
  have h₂ : ∑ x ∈ A, w x * (mix μ Y x)^2 ≤ C := by
    rw [sum_subset (subset_univ A) (fun x _ hx => by simp [hzero x hx])]
    exact he'.trans hc'
  have h₃ : ∑ x ∈ A, 2*C*(w x * mix μ Y x) ≤
      ∑ x ∈ A, (w x * (mix μ Y x)^2 + C^2 * w x) := by
    apply sum_le_sum
    intro x _
    nlinarith only [mul_nonneg (hw x) (sq_nonneg (mix μ Y x-C))]
  rw [← mul_sum, h₁, sum_add_distrib, ← mul_sum, hp] at h₃
  have hu : 1 ≤ C * P n := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  exact hu.trans (mul_le_mul_of_nonneg_left (steps P n hs) hc.le)

end StarGap
