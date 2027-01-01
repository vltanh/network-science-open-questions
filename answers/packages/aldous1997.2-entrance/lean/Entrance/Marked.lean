module

public import Entrance.Transfer
public import Entrance.GraphLaw

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

/-- Convergence of marked graph mass at one intensity determines the input normalization.
See `thm:graph-converse`. -/
theorem graphConverse (A : GraphArray) (s t K : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hclock : ∀ n, ClockEstimate (A.x n) (A.q n) s K) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact arrayConverse A.N A.x A.q s t K (A.observation s) p A.row A.pos A.rate hs
    (fun n => graphClockFacts (fun i => (A.pos n i).le) (A.rate n) hs (A.edges n) (hclock n))
    hp hpath hobs

/-- The mass law of a reference array determines the normalization of a converging array.
See `thm:mass-converse`. -/
theorem massConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t K : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hclock : ∀ n, ClockEstimate (A.x n) (A.q n) s K) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hA : MassLimit A μ) (hB : MassLimit B μ)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact graphConverse A s t K p hs hclock hp hpath
    (massTransfer A B μ s p hs hA hB hp.continuousAt href)

end Entrance
