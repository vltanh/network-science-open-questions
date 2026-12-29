module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace EvenFactors

/-- Multiplier upon inserting a unit of even size into a pairing with j units. -/
def insertion (u : ℝ) (j : ℕ) : ℝ := (2*(j:ℝ)+u)/(2*j+1)

/-- Normalizing polynomial of the tilted single-vertex overlap with q = d − 2. -/
def partition (q z : ℝ) : ℝ := q*(q-1)/2 + 2*q*z + z^2

def mean (q z : ℝ) : ℝ := (2*q*z+2*z^2) / partition q z

def variance (q z : ℝ) : ℝ :=
  (2*q*z+4*z^2) / partition q z - mean q z ^ 2

def curvature (q x : ℝ) : ℝ :=
  (1/x + 2/(2-x) + 1/(q-2+x))/2

/-- Mutual contiguity of event weights on a sequence of spaces. -/
def contiguous {Ω : ℕ → Type} (P Q : ∀ n, Set (Ω n) → ℝ) : Prop :=
  ∀ A : ∀ n, Set (Ω n),
    Filter.Tendsto (fun n => P n (A n)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => Q n (A n)) Filter.atTop (nhds 0)

/-- Conditioning on S followed by projection under f. -/
def restricted {Ω Γ : ℕ → Type} (P : ∀ n, Set (Ω n) → ℝ)
    (S : ∀ n, Set (Ω n)) (f : ∀ n, Ω n → Γ n) (n : ℕ) (A : Set (Γ n)) : ℝ :=
  P n (S n ∩ f n ⁻¹' A) / P n (S n)

end EvenFactors
-- END SHARED DEFINITIONS

open EvenFactors
open scoped Classical

namespace EvenFactorsChallenge

theorem completion (u : ℝ) (B : ℕ → ℝ) (t s : ℕ)
    (h : ∀ i, B (i+1) = insertion u (t+i) * B i) :
    B s = B 0 * ∏ i ∈ range s, insertion u (t+i) := by sorry

theorem tilt (q z : ℝ) (hq : q = 1 ∨ 2 ≤ q) (hz : 0 < z) :
    0 < variance q z ∧
    variance q z < mean q z * (2-mean q z) / 2 ∧
    variance q z ≤ (2-mean q z) * (q-2+mean q z) / q := by sorry

theorem strictGap (q z : ℝ) (hq : q = 1 ∨ 2 ≤ q) (hz : 0 < z) :
    curvature q (mean q z) < 1 / variance q z := by sorry

theorem gaussian (d : ℝ) (hd : 3 ≤ d) :
    mean (d-2) 1 = 4/d ∧
    variance (d-2) 1 = 4*(d-2)^2/(d^2*(d-1)) ∧
    variance (d-2) 1 * curvature (d-2) (4/d) = d/(2*(d-1)) ∧
    (1/2 : ℝ) / (1 - d/(2*(d-1))) = (d-1)/(d-2) := by sorry

theorem pathData (d : ℝ) (hd : 3 ≤ d) :
    let a := 2*(d-2)/(d*(d-1))
    let b := 2/(d*(d-1))
    let c := (d-2)*(d-3)/(d*(d-1))
    let H := (d-2)/d
    a+c = H ∧ b/(a+b) = 1/(d-1) ∧ c+a*b/(a+2*b) = H^2 := by sorry

theorem parityPower (u v : ℝ) :
    u-1 + 2 * ((u+v)/2-u) = v-1 := by sorry

theorem traceRecurrence (d : ℝ) (T : ℕ → ℝ)
    (h0 : T 0 = 2) (h1 : T 1 = d-2)
    (h : ∀ i, T (i+2) = (d-2)*T (i+1) + (d-1)*T i) (j : ℕ) :
    T j = (d-1)^j + (-1)^j := by sorry

theorem logMoment (U V u v : ℝ) :
    (U+V)/2 + (u^2-1)*U/2 + (v^2-1)*V/2 - 2*(v-1)*V =
      (u^2*U + (v-2)^2*V)/2 := by sorry

theorem projection {Ω Γ : ℕ → Type} (P Q : ∀ n, Set (Ω n) → ℝ)
    (S : ∀ n, Set (Ω n)) (f : ∀ n, Ω n → Γ n) (a b : ℝ)
    (hp : Filter.Tendsto (fun n => P n (S n)) Filter.atTop (nhds a))
    (hq : Filter.Tendsto (fun n => Q n (S n)) Filter.atTop (nhds b))
    (ha : 0 < a) (hb : 0 < b) (h : contiguous P Q) :
    contiguous (restricted P S f) (restricted Q S f) := by sorry

end EvenFactorsChallenge
