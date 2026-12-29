module

public import StarGap.ContactDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open StarGap
namespace StarGapChallenge

/-- A finite collection of independent good blocks with conditionally independent
accepted bridges is a probability law. -/
theorem blockLaw_total {B R : Type} (n : ℕ) (U : Finset B) (V : Finset R)
    (b : B → ℝ) (r : R → ℝ) (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y)) :
    (∀ ω ∈ blockSpace n U V, 0 ≤ blockLaw n U V b r good accept ω) ∧
    ∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω = 1 := by sorry

/-- The binomial expansion of the intersection moment, indexed by all
prescribed sets of marks. See `eq:series`. -/
theorem contactExpansion {Ω M : Type} (S : Finset Ω) (w : Ω → ℝ) (A : Finset M)
    (mark : Ω → M → Prop) (z : ℝ) :
    (∑ ω ∈ S, w ω * (z+1)^#(marked mark A ω)) =
      ∑ L ∈ A.powerset, z^#L * eventMass S w (allMarked mark L) := by sorry

/-- Summing the transition weights over arbitrary increasing lists. -/
theorem rowSeries {M : Type} [LinearOrder M] (A : Finset M)
    (f : M → ℝ) (K : M → M → ℝ) (F L z : ℝ)
    (h : rowBound A f K F L) (hz : 0 ≤ z) (hc : z * L < 1) :
    (∑ J ∈ A.powerset, z^#J * markCost f K J) ≤ 1 + z * F / (1 - z * L) := by sorry

/-- A finite-horizon estimate for the sample of blocks and bridges, uniform in
the number of units when the row bounds are uniform. -/
theorem blockMoment {B R E M : Type} [LinearOrder M] (n : ℕ)
    (U : Finset B) (V : Finset R) (b : B → ℝ) (r : R → ℝ)
    (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y))
    (A : Finset M) (mark : BlockSample B R n → M → Prop) (edge : M → E)
    (P : Finset E) (Q : BlockSample B R n → Finset E) (f : M → ℝ) (K : M → M → ℝ)
    (F L p : ℝ) (hp : 0 < p) (hp' : p < 1) (hc : (p⁻¹-1)*L < 1)
    (hrows : rowBound A f K F L)
    (he : ∀ ω ∈ blockSpace n U V, 0 < blockLaw n U V b r good accept ω →
      describes A mark edge P Q ω)
    (hj : contactBound (blockSpace n U V) (blockLaw n U V b r good accept) A mark f K) :
    (∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω * (p⁻¹)^#(P ∩ Q ω)) ≤
      1 + (p⁻¹-1) * F / (1 - (p⁻¹-1)*L) := by sorry

/-- Cubic error allowance in the row test with x = 1/(D-1). -/
theorem rowContraction (x e p L : ℝ) (hx : 0 < x) (he : 0 ≤ e)
    (hp : x+e ≤ p) (hp' : p < 1) (hl : L ≤ x+x^2+e) : (p⁻¹-1)*L < 1 := by sorry

end StarGapChallenge
