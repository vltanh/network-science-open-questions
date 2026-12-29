module

public import Posterior.Sufficient

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Posterior

variable {V : Type}

/-- Compare one scalar coordinate to an independent copy under positive association. See `lem:decouple`. -/
theorem decouple {Ω U : Type} [Fintype Ω] [Preorder U]
    (p : Ω → ℝ) (u : Ω → U) (v : Ω → ℕ) (n : ℕ)
    (hone : ∑ y, p y = 1) (hv : ∀ y, v y ≤ n)
    (ha : ∀ (g : U → ℝ), Monotone g → ∀ k < n,
      (∑ y, p y * g (u y)) * (∑ y, if k < v y then p y else 0) ≤
      ∑ y, if k < v y then p y * g (u y) else 0)
    (f : U → ℕ → ℝ) (hf : ∀ k < n, Antitone (fun u ↦ f u (k+1) - f u k)) :
    ∑ y, p y * f (u y) (v y) ≤ ∑ y, p y * ∑ z, p z * f (u y) (v z) := by
  let g (k : ℕ) (s : U) := f s k - f s (k+1)
  let tail (k : ℕ) := ∑ z, if k < v z then p z else 0
  have mono (k : ℕ) (hk : k < n) : Monotone (g k) := by
    intro s t h
    have h' := hf k hk h
    unfold g
    linarith
  have split (s : U) (y : Ω) :
      f s (v y) = f s 0 - ∑ k ∈ range n, if k < v y then g k s else 0 := by
    rw [← sum_subset (range_mono (hv y))
      (fun k _ hk ↦ ite_eq_right (fun h ↦ hk (mem_range.mpr h))),
      sum_ite_of_true (fun _ hk ↦ mem_range.mp hk)]
    unfold g
    rw [sum_range_sub']
    ring
  have mean (s : U) : ∑ z, p z * f s (v z) =
      f s 0 - ∑ k ∈ range n, g k s * tail k := by
    simp_rw [split, mul_sub, mul_sum]
    rw [sum_sub_distrib, ← sum_mul, hone, one_mul, sum_comm]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    unfold tail
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by split <;> ring
  simp_rw [mean]
  conv_lhs => simp only [split]
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  apply sub_le_sub_left
  rw [sum_comm, sum_comm (γ := Ω)]
  refine sum_le_sum fun k hk ↦ ?_
  have h := ha (g k) (mono k (mem_range.mp hk)) k (mem_range.mp hk)
  simpa only [sum_mul, mul_assoc, mul_ite, mul_zero, tail] using h

end Posterior
