module

public import SparseColours.SlopeDefs

@[expose] public section
open Filter
noncomputable section

namespace SparseColours

/-- Bounds on the slope of every chord ending at a given budget. -/
structure ChordLimit : Prop where
  thinning (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t * (threshold q t - threshold q s) ≤ (t-s) * threshold q t
  uniform (q : ℕ) [NeZero q] (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s < t →
      (q:ℝ) < (threshold q t - threshold q s)/(t-s) ∧
      (threshold q t - threshold q s)/(t-s) < (q:ℝ)+ε

end SparseColours
