module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace HyperbolicIsing

def bilinear {I : Type} [Fintype I] (p f g : I → ℝ) : ℝ :=
  ∑ i, p i * (f i * g i)

def incr {I : Type} (f : ℕ → I → ℝ) (k : ℕ) (i : I) : ℝ := f (k+1) i - f k i

end HyperbolicIsing
-- END SHARED DEFINITIONS

open HyperbolicIsing
open scoped Classical

namespace HyperbolicIsingChallenge

theorem reveals {I : Type} [Fintype I] (p : I → ℝ) (f g : ℕ → I → ℝ)
    (b : ℕ → ℝ) (n : ℕ) (h₀ : bilinear p (f 0) (g 0) = 0)
    (hf : ∀ k < n, bilinear p (incr f k) (g k) = 0)
    (hg : ∀ k < n, bilinear p (f k) (incr g k) = 0)
    (hb : ∀ k < n, bilinear p (incr f k) (incr g k) ≤ b k) :
    bilinear p (f n) (g n) ≤ ∑ k ∈ range n, b k := by sorry

theorem shells (S D : ℕ → ℝ) (A B : ℝ)
    (hs : BddAbove (Set.range S)) (hd : BddAbove (Set.range D))
    (ha : 0 < A) (hb : 0 < B)
    (hp : ∀ n, D n ^ 2 ≤ A * (⨆ m, S m))
    (hm : ∀ n, S n ≤ B * (⨆ m, D m)) :
    ∀ n, S n ≤ A * B ^ 2 := by sorry

theorem visual (r : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hd : ∀ i, r i i = 0) (hm : Monotone L)
    (he : ∀ i, r i (i+1) ≤ L (i+1) - L i)
    (ht : ∀ i j k l, r i l ≤ 2 * max (r i j) (max (r j k) (r k l)))
    (m n : ℕ) (hmn : m ≤ n) : r m n ≤ 2 * (L n - L m) := by sorry

theorem shadow {I J : Type} [Fintype I] [Fintype J]
    (t : J → ℝ) (a r : I → ℝ) (h : I → J → ℝ) (U : Finset I) (F M : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hcut : ∀ j, t j ≤ ∑ i, a i * h i j)
    (hn : ∀ i ∈ U, ∑ j, h i j ≤ r i * F)
    (hf : ∀ i ∉ U, ∑ j, h i j ≤ r i * M) :
    ∑ j, t j ≤ (∑ i ∈ U, a i * r i) * F + (∑ i ∈ Uᶜ, a i * r i) * M := by sorry

theorem descent (F : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (h₀ : F 0 ≤ K)
    (h : ∀ n > 0, F n ≤ F (n/4) / (2 * 4^6) + K / (2 * (n+1:ℝ)^6)) :
    ∀ n, F n ≤ K / (n+1:ℝ)^6 := by sorry

theorem schur {I : Type} [Fintype I] (H : I → I → ℝ) (f g : I → ℝ)
    (R C : ℝ) (hp : ∀ i j, 0 ≤ H i j) (hR : ∀ i, ∑ j, H i j ≤ R)
    (hC : ∀ j, ∑ i, H i j ≤ C) :
    (∑ i, ∑ j, H i j * f i * g j)^2 ≤ (R * ∑ i, f i ^ 2) * (C * ∑ j, g j ^ 2) := by sorry

theorem barrier (f : ℝ → ℝ) (d M t : ℝ) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hm : 0 < M) (hs : 4 * d * M * t < 1)
    (hc : ContinuousOn f (Set.Icc 0 t)) (h₀ : f 0 ≤ M)
    (hi : ∀ s ∈ Set.Icc 0 t, f s ≤ M + d * s * (f s)^2) :
    f t < 2 * M := by sorry

end HyperbolicIsingChallenge
