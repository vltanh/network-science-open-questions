module

public import ExcursionPoisson.Tests

public section
open Finset
open ExcursionPoisson
open scoped Classical

namespace ExcursionPoissonChallenge

theorem deletion (r x y : ℝ) :
    weight r (x + y) = weight r x + weight (r+x) y := by
  exact ExcursionPoisson.deletion r x y

theorem pair (r x y : ℝ) :
    Real.exp (-weight r (x+y)) =
      Real.exp (-weight r x) * Real.exp (-weight r y) *
        Real.exp (-(x*y*(r+(x+y)/2))) := by
  exact ExcursionPoisson.pair r x y

theorem derivative (r s : ℝ) :
    HasDerivAt (fun u => Real.exp (-weight u s))
      (-rate r s * Real.exp (-weight r s)) r := by
  exact ExcursionPoisson.derivative r s

theorem firstDrop (h : Finset ℕ → ℝ) (i : ℕ) :
    dropAt (lift h) i = lift (fun u => if i ∈ u then h u else 0) := by
  exact ExcursionPoisson.firstDrop h i

theorem linearLift (s : Finset ℕ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    linear s x (lift h) = lift (fun u => mass x u * h u) s := by
  exact ExcursionPoisson.linearLift s x h

theorem quadraticLift (s : Finset ℕ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    quadratic s x (lift h) = lift (fun u => (mass x u)^2 * h u) s := by
  exact ExcursionPoisson.quadraticLift s x h

theorem generator (s : Finset ℕ) (r : ℝ) (x : ℕ → ℝ) (h : Finset ℕ → ℝ) :
    lift (fun u => rate r (mass x u) * h u) s =
      r * linear s x (lift h) + quadratic s x (lift h) / 2 := by
  exact ExcursionPoisson.generator s r x h

theorem bound (s : Finset ℕ) (r : ℝ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hr : 0 ≤ r) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h₁ : ∀ i ∈ s, |dropAt f i s| ≤ 1)
    (h₂ : ∀ i ∈ s, ∀ j ∈ s.erase i, |dropAt (dropAt f i) j s| ≤ 4/3) :
    |r * linear s x f + quadratic s x f / 2| ≤
      r * mass x s + (∑ i ∈ s, (x i)^2) / 2 +
      (2/3) * ∑ i ∈ s, ∑ j ∈ s.erase i, x i*x j := by
  exact ExcursionPoisson.bound s r x f hr hx h₁ h₂

theorem palmChange (r a b x : ℝ) :
    HasDerivAt (change r a b) ((r+x)*a + b/2 + 2*a^2/3) x := by
  exact ExcursionPoisson.palmChange r a b x

theorem steinCost (s : Finset ℕ) (r a b : ℝ) (m x : ℕ → ℝ)
    (ha : ∑ i ∈ s, m i * x i = a)
    (hb : ∑ i ∈ s, m i * (x i)^2 = b) :
    (∑ i ∈ s, m i * change r a b (x i)) = cost r a b := by
  exact ExcursionPoisson.steinCost s r a b m x ha hb

theorem signedSquare (s : Finset ℕ) (p z : ℕ → ℝ) (a k : ℝ)
    (hp : ∑ i ∈ s, p i = 1)
    (hm : ∑ i ∈ s, p i * z i = a)
    (hv : ∑ i ∈ s, p i * (z i-a)^2 = a) :
    (∑ i ∈ s, p i * ((z i+k-a)^2 - a)) = k^2 := by
  exact ExcursionPoisson.signedSquare s p z a k hp hm hv

theorem clipping (s : Finset ℕ) (p q z : ℕ → ℝ) (c : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, 0 ≤ z i) (hc : 0 ≤ c) :
    (∑ i ∈ s, q i * min c (z i)) - (∑ i ∈ s, p i * z i) ≤
      c * ∑ i ∈ s, |p i - q i| := by
  exact ExcursionPoisson.clipping s p q z c hp hz hc

end ExcursionPoissonChallenge
