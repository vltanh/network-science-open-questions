module

public import StarGap.SixDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open StarGap
namespace StarGapChallenge

/-- Thinning the t-product law to the r-product law bounds the cost of an
increase in the independent parameter when pairs witness the event. -/
theorem pairIncrease {V : Type} (U : Finset V) (P : Finset V → Prop)
    (hp : increasing P)
    (he : ∀ F ∈ U.powerset, ¬ P ∅ → P F → ∃ e ∈ goodPairs U P, e ⊆ F)
    (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) (ht : t < 1) :
    eventMass U.powerset (atom U t) P - eventMass U.powerset (atom U r) P ≤
      2 * t * (t-r) * pairCount U P := by sorry

/-- Bound the probability cost of forcing at most two prescribed ports. -/
theorem localRepair {V : Type} (U H : Finset V) (hH : #H ≤ 2)
    (w : Finset V → ℝ) (r c L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < c) (hl : 0 < L)
    (hw : ∀ S ∈ U.powerset, c * L * atom U r S ≤ w S ∧ w S ≤ L * atom U r S)
    (A Z : Finset V → Prop)
    (ha : ∀ S ∈ U.powerset, A S → ∃ T ∈ U.powerset, Z T ∧ S ⊆ T ∧ T ⊆ S ∪ H) :
    c * r^2 * eventMass U.powerset w A ≤ eventMass U.powerset w Z := by sorry

/-- Numerical switch on six-port systems with at least three eligible squares. -/
theorem sixSwitch (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2) :
    sixBound (p-stepGap) (p+stepGap) := by sorry

/-- Explicit signed bound in dimension three, including source and exit bonds. -/
theorem threeSigned (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2)
    (Λ : Finset (Fin 3 → ℤ)) (hΛ : 0 ∉ Λ)
    {I C : Type} [Fintype I] (P : I → Λ → Finset (Fin 3 → ℤ))
    (extra : I → Finset C) (a : I → ℝ)
    (hP : ∀ i, regionTrace (latticeSteps 3) Λ (P i)) (ha : ∑ i, a i = 1) :
    (p-stepGap)^2 ≤ regionProb (latticeSteps 3) Λ (p-stepGap) *
      energy a (p+stepGap) (contacts P extra) := by sorry

/-- Explicit gap given the counting lower bound and the planar upper bound. -/
theorem threeGap (hp : 1/5 ≤ pBond (latticeSteps 3)) (hp' : pBond (latticeSteps 3) ≤ 1/2) :
    pBond (latticeSteps 3) + 1/1000000 ≤ pEIT (latticeSteps 3) := by sorry

end StarGapChallenge
