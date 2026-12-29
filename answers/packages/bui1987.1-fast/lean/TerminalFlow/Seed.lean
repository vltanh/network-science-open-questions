module

public import TerminalFlow.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TerminalFlow



/-- Separated marks leave a positive margin at degree three. See `lem:cubic`. -/
theorem cubic (s e t : ℤ) (hs : 0 ≤ s) (he : 200*e ≤ 201*s)
    (ht : 3*t ≤ s) : s ≤ 10*(3*s-2*e-2*t) := by
  linarith

/-- The local incidence bound suffices at higher degrees. See `lem:higher`. -/
theorem higher (d s e t : ℤ) (hd : 4 ≤ d) (hs : 0 ≤ s)
    (he : 200*e ≤ 201*s) (ht : 2*t ≤ ((d+1)/2-1)*s) :
    s ≤ 10*(d*s-2*e-2*t) := by
  have h₀ : (d+1)/2-1 ≤ d-3 := by omega
  have h := mul_le_mul_of_nonneg_right h₀ hs
  linarith

/-- Decomposing errors loses at most twice the number of connecting edges. See `lem:local`. -/
theorem localSaving (s x g k : ℤ) (hs : 0 ≤ s) (hx : 200*x ≤ 3*s)
    (hg : s ≤ 10*g) (hk : g-2*x ≤ k) : s ≤ 20*k := by
  linarith

/-- Boundary scans have geometric total cost. See `lem:geometric`. -/
theorem geometric (k : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (h : ∀ i, k (i+1) ≤ (1-δ)*k i) :
    δ*(∑ i ∈ range n, k i) + k n ≤ k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [h n]

/-- Replacing a minority piece saves more internal edges than it can lose. See `lem:core`. -/
theorem uniformCore (c m old new : ℤ) (hc : m < c)
    (h : new ≤ old - c + m) : new < old := by
  linarith

end TerminalFlow
