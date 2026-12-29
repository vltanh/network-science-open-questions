module

public import StarGap.PathDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open StarGap MeasureTheory
namespace StarGapChallenge

/-- Thin a crossing to a trace of pairs without adding an incidence. -/
theorem thinTrace {B V : Type} [Fintype B] (U X : B → Finset V) (A Z : V → Prop)
    (h : crosses A Z X) (hx : ∀ b, X b ⊆ U b) :
    ∃ P, trace U A Z P ∧ ∀ b, P b ⊆ X b := by sorry

/-- A path of infinite range from the root crosses every finite interior. -/
theorem pathCrosses {G : Type} [AddCommGroup G] (N Λ : Finset G)
    (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (x : ℕ → G) (hx : escapes N x) :
    crosses (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) (observed N Λ C x) := by sorry

/-- The critical bond probability is strictly below every attainable intersection
rate, with a uniform gap. The coloring identifies the root component of the cover. -/
theorem criticalGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (hp : 0 < pBond N) (hp' : pBond N < 1) :
    pBond N < pEIT N := by sorry

/-- Strict separation on the nearest-neighbor integer lattice, given
nontriviality of its bond threshold. -/
theorem latticeGap (d : ℕ) (hd : 2 ≤ d)
    (hp : 0 < pBond (latticeSteps d)) (hp' : pBond (latticeSteps d) < 1) :
    pBond (latticeSteps d) < pEIT (latticeSteps d) := by sorry

end StarGapChallenge
