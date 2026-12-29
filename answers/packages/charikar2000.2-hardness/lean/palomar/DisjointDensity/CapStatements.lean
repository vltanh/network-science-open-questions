module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- Near the upper bound the omitted mass and the side imbalance are small.
See `lem:capDeficit`. -/
theorem capDeficit (P K s t e q δ D : ℝ)
    (hp : 4 ≤ P) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : e ≤ s*t) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (hscore : P^2 ≤ K+D+P*(e/Real.sqrt (s*t))) (hpos : 0 < s*t) :
    q ≤ D ∧ P*δ ≤ 4*D ∧ (P-s)^2 ≤ 4*D ∧ (P-t)^2 ≤ 4*D := by sorry

/-- Rounding block profiles with a cap on the overlap. See `thm:portCut`. -/
theorem portCut (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hB : B ≤ a^2)
    (r L K P s t e q δ : ℝ) (hr : 1 ≤ r) (hL : 100*(a:ℝ)^4*r ≤ L)
    (hK : 0 ≤ K) (hP : P = a*L+K) (hs : 0 < s) (ht : 0 < t)
    (he : e ≤ s*t) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hcov : ∀ i, L-δ ≤ x i+y i)
    (hsx : s ≤ K + ∑ i, x i) (hty : t ≤ K + ∑ i, y i)
    (hbl : ∑ i, min (x i) (y i) * (max (x i) (y i) - 1) ≤ q)
    (hport : ∑ p ∈ (univ.filter fun p : V × V => H p.1 p.2),
      max 0 (r+x p.1-L) * max 0 (r+y p.2-L) ≤ q)
    (hscore : P^2 ≤ K + (B+1/2 : ℝ)*r^2 + P*(e/Real.sqrt (s*t))) :
    Bisects H B := by sorry

end DisjointDensityChallenge
