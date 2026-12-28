module

public import ExcessFraction.Answer

public section
open Finset
open ExcessFraction
open scoped Classical

namespace ExcessFractionChallenge

theorem quotient (f : ℝ → ℝ) (q x a b : ℝ) (hf : ∀ z, HasDerivAt f (f (q*z)) z)
    (h₀ : f ((a+b)*x) ≠ 0) (h₁ : f ((q*a+b)*x) ≠ 0) :
    ratio f q x (a,b) =
      1 / (1-(q-1)*x * branch q (ratio f q x) (a,b)) := by
  exact ExcessFraction.quotient f q x a b hf h₀ h₁

theorem point (f : ℝ → ℝ) (q t z : ℝ) (hf : ∀ x, HasDerivAt f (f (q*x)) x)
    (ht : 0 < t) (h₀ : f ((-z/t) * Real.exp (-t/2)) ≠ 0) :
    HasDerivAt (fun y => -t * Real.log (f ((-y/t) * Real.exp (-t/2))))
      (Real.exp (-t/2) * ratio f q ((-z/t)*Real.exp (-t/2)) (1,0)) z := by
  exact ExcessFraction.point f q t z hf ht h₀

theorem stable {X : Type} (K : (X → ℝ) → X → ℝ) (d n : ℕ) (hd : n ≤ d) :
    cut K d n = cut K n n := by
  exact ExcessFraction.stable K d n hd

theorem expansion {X : Type} (K : (X → ℝ) → X → ℝ) (n : ℕ) (x : X) :
    cut K (n+1) (n+1) x =
      ∑ i ∈ range (n+1), K (cut K i i) x * cut K (n-i) (n-i) x := by
  exact ExcessFraction.expansion K n x

theorem branchNonneg (q : ℝ) (hq : 0 ≤ q) (d n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ cut (branch q) d n (a,b) := by
  exact ExcessFraction.branchNonneg q hq d n a b ha hb

theorem scalarNonneg (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (d n i : ℕ) :
    0 ≤ cut (scalar a) d n i := by
  exact ExcessFraction.scalarNonneg a ha d n i

theorem fejer (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ residual m x ∧ residual m x ≤ (m:ℝ)^2 ∧
    (1-x) * residual m x ≤ 1 := by
  exact ExcessFraction.fejer m x hx hx'

theorem matching {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n) :
    (∑ i, a.w i * test (n+2) (a.x i)) = ∑ i, b.w i * test (n+2) (b.x i) := by
  exact ExcessFraction.matching a b n h

theorem comparison {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n) :
    value a 1 - value b 1 ≤
      2 * (value a 1 - shrink (n+2) * value a (shrink (n+2))) := by
  exact ExcessFraction.comparison a b n h

theorem tree (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) :
    (1-T)^2 ≤ 2*(1-T*Real.exp (1-T)) := by
  exact ExcessFraction.tree T ht hu

theorem endpoint {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n)
    (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) (he : T*Real.exp (1-T) = shrink (n+2))
    (hb : value a 1 - shrink (n+2) * value a (shrink (n+2)) ≤ Real.exp 1*(1-T)) :
    value a 1 - value b 1 ≤ 2 * Real.sqrt 2 * Real.exp 1 / (n+2:ℝ) := by
  exact ExcessFraction.endpoint a b n h T ht hu he hb

theorem factorial {ι : Type} [Fintype ι] (r : ℕ) (z : ℝ) (w v : ι → ℝ)
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, w i = 1)
    (hm : ((r:ℝ)+1)*(r+2)/4 ≤ ∑ i, w i * v i) :
    (r.factorial:ℝ) * (z/4)^r ≤
      z^r * (∑ i, w i * (v i)^r) / r.factorial := by
  exact ExcessFraction.factorial r z w v hz hw hv hs hm

theorem discrete (f : ℝ → ℝ) (q x : ℝ) (hf : ∀ i : ℕ, f (q^i*x) ≠ 0)
    (ht : HasSum (fun k : ℕ => weight q x k * f (q^k*x)) (f (q*x))) :
    ratio f q x (1,0) = 1 / (1 - ∑' i : ℕ, weight q x (i+1) *
      ∏ j ∈ range i, ratio f q (q^(j+1)*x) (1,0)) := by
  exact ExcessFraction.discrete f q x hf ht

theorem sharp (n : ℕ) :
    Real.exp 1 / (n+3:ℝ) ≤ Real.exp 1 * (1-passage 1 (n+1) (Real.exp 1)⁻¹) ∧
    Real.exp 1 * (1-passage 1 (n+1) (Real.exp 1)⁻¹) ≤ Real.exp 1 / (n+2:ℝ) := by
  exact ExcessFraction.sharp n

end ExcessFractionChallenge
