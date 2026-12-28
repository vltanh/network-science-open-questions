module

public import BisectionBounds.Defs

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

lemma bessel (n : ℕ) (x y f : Vec) (N : ℝ) (hp : 0 < N) (hx : len n x = N)
    (hy : len n y = N) (hxy : inn n x y = 0) :
    (inn n f x) ^ 2 + (inn n f y) ^ 2 ≤ N * len n f := by
  let a := inn n f x
  let b := inn n f y
  have h : 0 ≤ N ^ 2 * len n f + a ^ 2 * len n x + b ^ 2 * len n y +
      (2 * a * b) * inn n x y - (2 * N * a) * inn n f x - (2 * N * b) * inn n f y := by
    unfold len inn
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_nonneg
    intro i _
    convert sq_nonneg (N * f i - a * x i - b * y i) using 1
    ring
  rw [hx, hy, hxy] at h
  change 0 ≤ N ^ 2 * len n f + a ^ 2 * N + b ^ 2 * N + (2 * a * b) * 0 -
    (2 * N * a) * a - (2 * N * b) * b at h
  change a ^ 2 + b ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma cliqueIdentity (s : Finset ℕ) (x : Vec) :
    clique s x = s.card * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i) ^ 2 := by
  have h (i : ℕ) :
      (∑ j ∈ s, (x i - x j) ^ 2) = s.card * x i ^ 2 + (∑ j ∈ s, x j ^ 2)
        - 2 * x i * ∑ j ∈ s, x j := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul]
    ring
  unfold clique
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const,
    ← sum_mul, ← mul_sum, nsmul_eq_mul]
  ring

lemma capBessel (n : ℕ) (u s : Vec) (hn : 0 < n) (hu : len n u = 1)
    (hs : Balanced n s) : (inn n u 1) ^ 2 + (inn n u s) ^ 2 ≤ n := by
  have h₁ : len n 1 = n := by simp [len]
  have h₂ : len n s = n := by
    unfold len
    calc
      _ = ∑ _ ∈ range n, (1 : ℝ) := sum_congr rfl fun i hi => hs.1 i (mem_range.mp hi)
      _ = n := by simp
  have h₃ : inn n 1 s = 0 := by simpa [inn] using hs.2
  simpa [hu] using bessel n 1 s u n (by positivity) h₁ h₂ h₃

end BisectionBounds
