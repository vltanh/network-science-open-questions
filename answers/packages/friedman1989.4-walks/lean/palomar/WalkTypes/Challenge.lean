module

public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Principal polynomials of compressed walk types

The statements cover escape of finite walks, summation by multiplicity,
lazy radial averaging and extraction of the principal polynomial at every order.
The last theorem uses explicit bounds on the type slices and trace limits.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

/-- Survival mass at each state of a finite transition matrix. -/
def survive {I : Type} [Fintype I] (B : I → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => ∑ y, B x y * survive B n y

/-- Average with the law of the reduced length of a word of duration t. -/
def avg (p : ℕ → ℕ → ℝ) (t : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (t + 1), p t k * f k

/-- Lazy radial transition on the regular tree of degree q + 1. -/
def radial (q : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k / 2 + (if k = 0 then f 1 / 2 else (q * f (k+1) + f (k-1)) / (2 * (q+1)))

/-- Geometric moment ratio away from the root. -/
def rate (q z : ℝ) : ℝ :=
  1/2 + (q * z + z⁻¹) / (2 * (q+1))

/-- Coefficient of the constant sequence at order i. -/
def unitCoeff (i : ℕ) : ℝ :=
  if i = 0 then 1 else 0

/-- Total normalized coefficient for reduced length k, grouped by compressed length. -/
def layer (u : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), u k m

/-- Order r extraction at sample size a times 2 to the L. -/
def sample (a L : ℕ) : ℝ := (a : ℝ) * 2 ^ L

/-- The trace multiplied by the sampling size to order r, after centering. -/
def centered (r : ℕ) (U : ℕ → ℕ → ℝ) (a L : ℕ) : ℝ :=
  sample a L ^ r * (U a L - 1)

/-- Polynomial in the scaling parameter for a finite trace expansion. -/
def expansion (r b : ℕ) (p : ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℕ → ℝ) (a L : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (avg p (b*L) (layer (u (r-j))) - unitCoeff (r-j)) * sample a L ^ j

end WalkTypes

open WalkTypes

namespace WalkTypesChallenge

theorem balance {V : Type} [Fintype V] (a c : V → ℕ) (D : ℕ) (hD : 3 ≤ D)
    (h : ∀ v, a v ≤ D)
    (hs : ∑ v, a v = ∑ v, c v)
    (h1 : ∀ v, a v = 1 → D-1 ≤ c v)
    (h2 : ∀ v, 2 ≤ a v → D ≤ c v) :
    ∀ v, a v ≠ 0 → a v = D := by sorry

theorem escape {I : Type} [Fintype I] (B : I → I → ℝ)
    (hp : ∀ x y, 0 ≤ B x y) (hs : ∀ x, ∑ y, B x y ≤ 1)
    (he : ∀ S : Finset I, S.Nonempty → ∃ x ∈ S, ∑ y ∈ S, B x y < 1) :
    ∃ b : ℕ, 0 < b ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n x, survive B (b*n) x ≤ ρ^n := by sorry

theorem slices (k : ℕ) (u v : ℕ → ℝ) (C z : ℝ)
    (hc : 0 ≤ C) (hz : 0 < z) (hz' : z < 1)
    (h0 : ∀ m, k < m → u m = 0)
    (h : ∀ m, |u m - v m| ≤ C * z^(2 * max k m)) :
    Summable v ∧ |∑ m ∈ range (k+1), u m - ∑' m, v m| ≤ C * z^k / (1-z) := by sorry

theorem moment (p : ℕ → ℕ → ℝ) (q z : ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (h0 : p 0 0 = 1)
    (hr : ∀ t f, avg p (t+1) f = avg p t (radial q f))
    (hq : 1 < q) (hz : 0 < z) (hz' : z < 1) (hx : 1 < q*z) :
    0 ≤ rate q z ∧ rate q z < 1 ∧ ∀ t, avg p t (fun k => z^k) ≤ rate q z ^ t := by sorry

theorem isolate (r : ℕ) (X : ℕ → ℕ → ℝ)
    (h : ∀ a : ℕ, 0 < a → Tendsto
      (fun L => ∑ j ∈ range (r+1), X L j * (a : ℝ)^j) atTop (𝓝 0)) :
    Tendsto (fun L => X L 0) atTop (𝓝 0) := by sorry

theorem identify (p : ℕ → ℕ → ℝ) (b : ℕ) (z C v : ℝ)
    (P : Polynomial ℝ) (f : ℕ → ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hz : 0 < z) (hc : 0 ≤ C)
    (hm : Tendsto (fun L => avg p (b*L) (fun k => z^k)) atTop (𝓝 0))
    (hf : ∀ k : ℕ, |f k - P.eval (k : ℝ)| ≤ C * z^k)
    (ht : Tendsto (fun L => avg p (b*L) f - v) atTop (𝓝 0)) :
    P = Polynomial.C v := by sorry

theorem evaluate (r b : ℕ) (q z C : ℝ) (p U : ℕ → ℕ → ℝ)
    (u : ℕ → ℕ → ℕ → ℝ) (A : ℕ → Polynomial ℝ) (P : Polynomial ℝ)
    (hb : 0 < b) (hq : 1 < q) (hz : 0 < z) (hz' : z < 1)
    (hx : 1 < q*z) (hc : 0 ≤ C)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hr : ∀ t f, avg p (t+1) f = avg p t (radial q f))
    (h0 : ∀ k m, k < m → u r k m = 0)
    (hSlices : ∀ k m : ℕ, |u r k m - (A m).eval (k : ℝ)| ≤ C * z^(2 * max k m))
    (hSum : ∀ k : ℕ, P.eval (k : ℝ) = ∑' m, (A m).eval (k : ℝ))
    (hGiant : ∀ a, 0 < a → Tendsto (centered r U a) atTop (𝓝 0))
    (hSeries : ∀ a, 0 < a → Tendsto
      (fun L => centered r U a L - expansion r b p u a L) atTop (𝓝 0)) :
    P = Polynomial.C (unitCoeff r) ∧ ∀ k : ℕ, Summable (fun m => (A m).eval (k : ℝ)) := by sorry

end WalkTypesChallenge
