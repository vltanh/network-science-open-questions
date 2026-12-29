module

public import ExcursionMax.Intervals

public section
open Finset
open ExcursionMax
open scoped Classical

namespace ExcursionMaxChallenge

theorem split (t x y : ℝ) : F t (x+y) = F t x + F (t-x) y := by
  exact ExcursionMax.split t x y

theorem monotonicity (t a b : ℝ) (hab : a ≤ b) : F t a ≤ F t b := by
  exact ExcursionMax.monotonicity t a b hab

theorem tilt (z m : ℝ) : z * m ≤ 3 * z ^ 2 / 20 + 5 * m ^ 2 / 3 := by
  exact ExcursionMax.tilt z m

theorem drift (t s : ℝ) (hs : 0 ≤ s) : 19 * s^3 / 120 - C t ≤ F t s := by
  exact ExcursionMax.drift t s hs

theorem envelope (t : ℝ) (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, 0 ≤ x i)
    (hy : ∀ i < n, y i ≤ 3 * (x i)^3 / 20) :
    Real.exp (-F t (∑ i ∈ range n, x i)) * (∏ i ∈ range n, Real.exp (y i)) ≤
      Real.exp (C t) * (∏ i ∈ range n, Real.exp (-(x i)^3 / 120)) := by
  exact ExcursionMax.envelope t x y n hx hy

theorem alternating (n k : ℕ) :
    alt (n+1) k = (-1 : ℝ)^k * n.choose k := by
  exact ExcursionMax.alternating n k

theorem truncation (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hm : ∀ j : ℕ, Summable fun n : ℕ => p n * (n.choose j : ℝ)) (k : ℕ) :
    |cdfSum p k - p 0| ≤ moment p (k+1) := by
  exact ExcursionMax.truncation p hp hm k

theorem inversion (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hm : ∀ j : ℕ, Summable fun n : ℕ => p n * (n.choose j : ℝ))
    (D B : ℝ) (hb : ∀ j, moment p j ≤ D * (B^j / (j.factorial : ℝ))) :
    HasSum (fun j => (-1 : ℝ)^j * moment p j) (p 0) := by
  exact ExcursionMax.inversion p hp hm D B hb

theorem cutoff (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    b^(k+1) - a^(k+1) ≤ (↑k+1) * (b-a) * b^k := by
  exact ExcursionMax.cutoff a b ha hab k

theorem cells (t : ℝ) (a x b : ℕ → ℝ) (k : ℕ)
    (ha : ∀ i < k, a i ≤ x i) (hb : ∀ i < k, x i ≤ b i) :
    Real.exp (-F t (∑ i ∈ range k, b i)) ≤ Real.exp (-F t (∑ i ∈ range k, x i)) ∧
    Real.exp (-F t (∑ i ∈ range k, x i)) ≤ Real.exp (-F t (∑ i ∈ range k, a i)) := by
  exact ExcursionMax.cells t a x b k ha hb

end ExcursionMaxChallenge
