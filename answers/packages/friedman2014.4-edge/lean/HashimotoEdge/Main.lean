module

public import HashimotoEdge.Roots
public import HashimotoEdge.Continuation
public import HashimotoEdge.Propagation
public import HashimotoEdge.Extremal
public import HashimotoEdge.Parity

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

/-- A pole obstruction under the approach and gap conditions. See `thm:obstruct`. -/
theorem obstruction (s : ℝ) (f : ℕ → ℂ) (B S : ℕ → Set ℝ) (u n : ℕ)
    (hs : 0 < s) (hu : u < n) (h₀ : (fresh B S u).Nonempty)
    (hg : ∀ j ≥ u, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ u, ∀ x ∈ fresh B S j, Across (S (j+1)) x)
    (hp : Poles s f (fresh B S n)) : ¬ Fits s f := by
  intro hf
  exact cascade B S u n hu h₀ hg ha (finitePoles s f (fresh B S n) hs hf hp)

end HashimotoEdge
