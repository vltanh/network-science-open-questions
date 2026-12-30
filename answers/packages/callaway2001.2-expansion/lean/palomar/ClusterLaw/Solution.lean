module

public import ClusterLaw.Renewal

public section
open Finset Filter PowerSeries
open ClusterLaw
open scoped Classical

namespace ClusterLawChallenge

theorem existence (a : ℝ) (ha : 0 ≤ a) : ∃ f, equation a f := by
  exact ClusterLaw.existence a ha

theorem flux (a : ℝ) (f : ℝ⟦X⟧) (hf : equation a f) (k j : ℕ) :
    (1 + a*(k+1:ℝ)/(j+1)) * coeff (k+1) (f^(j+1)) =
      coeff k (f^j) + a*(k+1:ℝ)/(j+2) * coeff (k+1) (f^(j+2)) := by
  exact ClusterLaw.flux a f hf k j

theorem passage (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) (hf : equation a f)
    (k N j : ℕ) (hk : k < N) (hj : j ≤ N) :
    (∑ i ∈ range N, coeff k (f^i) * step a (k+1) i j) = coeff (k+1) (f^j) := by
  exact ClusterLaw.passage a ha f hf k N j hk hj

theorem productLaw (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) (hf : equation a f)
    (n k : ℕ) (hk : k ≤ n+1) (j : Fin (n+2)) :
    transfer a n k 0 j = coeff k (f^j.val) := by
  exact ClusterLaw.productLaw a ha f hf n k hk j

theorem solution (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) :
    equation a f ↔ f = mk (weight a) := by
  exact ClusterLaw.solution a ha f

theorem absorbed (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (∑ i : Fin (k+2), transfer a k k 0 i * ∏ r ∈ range (i.val+1), loss a (k+1) (r+1)) =
      a*(k+1:ℝ)*weight a (k+1) := by
  exact ClusterLaw.absorbed a ha k

theorem balance (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (∑ k ∈ range (n+1), a*k*weight a k) + (∑ i, transfer a n n 0 i) = 1 := by
  exact ClusterLaw.balance a ha n

theorem moment (a : ℝ) (ha : 0 < a) :
    (∀ k, 0 ≤ weight a k) ∧ Summable (fun k : ℕ => (k:ℝ)*weight a k) ∧
      a * (∑' k : ℕ, (k:ℝ)*weight a k) ≤ 1 := by
  exact ClusterLaw.moment a ha

theorem truncation (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖law a z - ∑ k ∈ range N, (weight a k : ℂ)*z^k‖ ≤ 1/(a*N) := by
  exact ClusterLaw.truncation a ha N hN z hz

theorem differential (a : ℝ) (ha : 0 < a) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (law a) z ∧
      law a z + a*z*(1-law a z)*deriv (law a) z = z := by
  exact ClusterLaw.differential a ha z hz

theorem zeroParameter (z : ℂ) : law 0 z = z := by
  exact ClusterLaw.zeroParameter z

theorem renewal (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    tail a n = (if n = 0 then 1 else 0) +
      ∑ p ∈ antidiagonal n, (a*p.1*weight a p.1)*tail a p.2 := by
  exact ClusterLaw.renewal a ha n

theorem probability (a : ℝ) (ha : 0 < a) :
    (∀ n, 0 ≤ tail a n) ∧ Summable (weight a) ∧ (∑' n, weight a n) ≤ 1 := by
  exact ClusterLaw.probability a ha

theorem extinction (a : ℝ) (ha : 0 < a) :
    a * (∑' k : ℕ, (k:ℝ)*weight a k) =
      if a ≤ 1/4 then (1 - Real.sqrt (1-4*a))/2 else 1 := by
  exact ClusterLaw.extinction a ha

end ClusterLawChallenge
