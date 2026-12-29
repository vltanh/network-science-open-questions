module

public import Shrink.Window

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Shrink

variable {V : Type} [Fintype V]

/-- Adding one summand contracts the factorial average. See `lem:decay`. -/
theorem decay (I : Type) [Fintype I] (j : I → ℕ) (w : I → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * ((1-p) / ((j i+2).factorial : ℝ) + p / ((j i+3).factorial : ℝ))
      ≤ (1-2*p/3) * ∑ i, w i / ((j i+2).factorial : ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : ((j i + 3).factorial : ℝ) =
      ((j i : ℝ) + 3) * ((j i + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (j i+2)]
    push_cast
    ring
  have hf : 0 < ((j i + 2).factorial : ℝ) := by positivity
  rw [he]
  have h : p / (((j i : ℝ) + 3) * ((j i + 2).factorial : ℝ)) ≤
      p / (3 * ((j i + 2).factorial : ℝ)) :=
    div_le_div_of_nonneg_left hp (by positivity)
      (mul_le_mul_of_nonneg_right (by simp) hf.le)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (hw i)) ?_
  exact le_of_eq (by ring)

/-- Only the boundary call can be undecided between the two regimes. See `thm:two`. -/
theorem twoValues (I K : Type) (n s : ℕ) (F : Finset ℕ)
    (A : ℕ → Finset I) (S : ℕ → I → Finset K)
    (x y : ℕ → I → K → ℝ) (c : ℕ → I → ℝ) (q U L : ℝ)
    (hf : F ⊆ range n) (hs : s ≤ n)
    (hc : ∀ t < n, t ∈ F ↔ ∀ i ∈ A t, paths (c t i) (S t i) (x t i) (y t i) < q)
    (hr : ∀ t < s-1, ∀ i ∈ A t,
      star (c t i) (S t i) (x t i) ≤ q+U ∧
      U < ∑ k ∈ S t i, max (x t i k - y t i k) 0)
    (ha : ∀ t < n, s ≤ t → ∃ i ∈ A t,
      q+L ≤ star (c t i) (S t i) (x t i) ∧
      (∑ k ∈ S t i, max (x t i k - y t i k) 0) ≤ L) :
    F.card = s-1 ∨ F.card = s := by
  have hs1 : ∀ t < s-1, t ∈ F := by
    intro t ht
    apply (hc t (by omega)).mpr
    intro i hi
    rw [shortfall]
    obtain ⟨ha₁, ha₂⟩ := hr t ht i hi
    linarith
  have hs2 : ∀ t < n, s ≤ t → t ∉ F := by
    intro t ht hts h
    obtain ⟨i,hi,ha₁,ha₂⟩ := ha t ht hts
    have hlt := (hc t ht).mp h i hi
    rw [shortfall] at hlt
    linarith
  have := locate n (s-1) s F hf hs1 hs2
  omega

end Shrink
