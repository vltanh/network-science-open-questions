module

public import Equitable.Blocks

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Equitable

variable {V : Type} [Fintype V]

/-- A prescribed overlap reverses a common-neighbor comparison. See `lem:pivot`. -/
theorem pivot (m p q a b w z i e : ℝ)
    (hw : w = a*p+b*q) (hz : z = a*q+b*p+i)
    (hg : |(a-b)*(p-q)-m*(p-q)^2| ≤ e)
    (hi : m*(p-q)^2 + 3*e < i) : w+e < z-e := by
  linarith [(abs_le.mp hg).2]

/-- The zero-mean constraint determines the difference of densities. See `lem:tilt`. -/
theorem tiltedCounts (m p q s : ℝ) (hm : 0 < m)
    (h : (1/2-s)*(m*(m-1)*p) = (1/2+s)*(m^2*q)) :
    m*(p-q) = p + 2*s*((m-1)*p+m*q) := by
  apply mul_left_cancel₀ (ne_of_gt hm)
  linarith

end Equitable
