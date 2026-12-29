module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LateClique

/-- Probability of fewer than three arrivals. -/
def miss (z : ℝ) : ℝ := (1 + z + z^2/2) / Real.exp z

/-- Cutoff for the clock run at speed equal to the active count minus three. -/
def budget (m : ℝ) : ℝ := Real.log m + 2 * Real.log (Real.log m) + 8

/-- Contribution from a reservation, with a bound on the ordinary duration. -/
def reserve (m T : ℝ) : ℝ :=
  m^4/24 * Real.exp (-(4 * budget m + 18 * T)) * (1/2 - m * miss (budget m))

end LateClique
-- END SHARED DEFINITIONS

open LateClique
open scoped Classical

namespace LateCliqueChallenge

theorem eligible (i a f : ℝ) (hi : 0 < i) (ha : 4 ≤ a) (hd : 2*i ≤ 3*a)
    (hf : a*(a-3)/2 ≤ f) : 1/f ≤ 18/i^2 := by sorry

theorem hazard (a b c a' b' c' : ℝ → ℝ)
    (hi : a 0 ≤ 1 ∧ b 0 ≤ 1 ∧ c 0 ≤ 1)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (a' t) t ∧ a' t ≤ -a t)
    (hb : ∀ t, 0 ≤ t → HasDerivAt b (b' t) t ∧ b' t ≤ a t - b t)
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (c' t) t ∧ c' t ≤ b t - c t)
    (z : ℝ) (hz : 0 ≤ z) : c z ≤ miss z := by sorry

theorem cutoff (m : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    m * miss (budget m) ≤ 1/8 := by sorry

theorem lower (m T : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    1/(64 * Real.exp (32 + 18*T)) ≤ reserve m T * (Real.log m)^8 := by sorry

theorem separation (m p : ℕ → ℝ) (T : ℝ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hp : ∀ᶠ n in Filter.atTop, reserve (m n) T ≤ p n) :
    Filter.Tendsto (fun n => (m n + 4)^2 * p n) Filter.atTop Filter.atTop := by sorry

theorem generator {I V : Type} (E : Finset I) (U : Finset V)
    (x y : I → V) (w : I → ℝ) (q r : V → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hq : ∀ h : V → ℝ, ∑ e ∈ E, w e * (h (x e) + h (y e)) = ∑ v ∈ U, q v * h v)
    (hr : ∀ v ∈ U, (q v - 1) * (r v ^ 2 - 1) ≤ 0) :
    ∑ e ∈ E, w e * (r (x e) * r (y e) - 1) ≤ (∑ v ∈ U, (r v ^ 2 - 1)) / 2 := by sorry

theorem switchBound {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (q : J → ℝ) (s : I → J → ℝ) (L R : ℝ)
    (hl : 0 < L) (hr : 2*R ≤ L) (hq : ∀ j ∈ B, 0 ≤ q j)
    (hf : ∀ i ∈ A, L * p i ≤ ∑ j ∈ B, s i j)
    (hb : ∀ j ∈ B, ∑ i ∈ A, s i j ≤ R * q j) :
    2 * ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by sorry

theorem tailLimit (p b d g h : ℕ → ℝ) (c : ℝ)
    (hb : ∀ j, 0 < b j) (hp : p 0 = 1) (h0 : g 0 = 1)
    (hd : ∀ j, d j * p (j+1) = b j * p j + h j)
    (hg : ∀ j, g (j+1) * b j = g j * d j)
    (hc : Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 / g j) Filter.atTop (nhds c))
    (hs : Summable (fun j => g j * h j / b j))
    (hn : ∀ j, 0 < g j) :
    Filter.Tendsto (fun j : ℕ => (j:ℝ)^4 * p j) Filter.atTop
      (nhds (c * (1 + ∑' j, g j * h j / b j))) := by sorry

end LateCliqueChallenge
