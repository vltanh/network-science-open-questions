module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Occupation

variable {V : Type} [Fintype V]

def mass (p : V → ℝ) (E : Set V) : ℝ := ∑ i, if i ∈ E then p i else 0

def cost (p q : V → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

def act (P : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := ∑ y, P x y * f y

def noise (π : V → ℝ) (P : V → V → ℝ) (g : V → ℝ) : ℝ :=
  ∑ x, π x * ∑ y, P x y * (g y - act P g x) ^ 2

end Occupation
-- END SHARED DEFINITIONS

open Occupation
open scoped Classical

namespace OccupationChallenge

theorem window {X : Type} [Fintype X] (p q T : X → ℝ) (E : Set X) (s L m r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∑ i, q i = 1)
    (ht : ∀ i, q i = p i * Real.exp (s * T i - L))
    (hs : 0 ≤ s) (hr : 0 < r) (he : ∀ i, m - r < T i → i ∈ E) :
    Real.exp (L - s * (m + r)) * (1 - ∑ i, q i * ((T i - m) / r) ^ 2) ≤ mass p E := by sorry

theorem changeLaw {X : Type} [Fintype X] (p q : X → ℝ) (E : Set X) (η K : ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1)
    (hη : η < 1) (hE : 1 - η ≤ mass q E) (hK : cost p q ≤ K) :
    Real.exp (-(K + Real.log 2) / (1 - η)) ≤ mass p E := by sorry

theorem rowCost {X : Type} [Fintype X] (w h : X → ℝ) (a t c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) (ha : ∑ i, w i * h i = a)
    (hc : 0 < c) (hv : c ≤ 1 + t * a) (hu : ∀ i, 0 < 1 + t * h i) :
    ∑ i, w i * (1 + t * h i) * Real.log ((1 + t * h i) / (1 + t * a)) ≤
      t ^ 2 / c * ∑ i, w i * (h i - a) ^ 2 := by sorry

theorem meanShift {X : Type} [Fintype X] (π : X → ℝ) (P : X → X → ℝ) (g : X → ℝ) (t : ℝ)
    (hr : ∀ x, ∑ y, P x y = 1) (hs : ∀ y, ∑ x, π x * P x y = π y) :
    ∑ x, π x * (1 + t * (g x + act P g x)) * (g x - act P g x) = t * noise π P g := by sorry

theorem transient (z b : ℝ) (n : ℕ) (hz : -1 ≤ z) (hb : 0 < b) (hl : z ≤ 1 - b) :
    |∑ k ∈ range n, z ^ k| ≤ 2 / b := by sorry

theorem rowDrift {X : Type} [Fintype X] (w h : X → ℝ) (a t c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) (ha : ∑ i, w i * h i = a)
    (hc : 0 < c) (hv : c ≤ 1 + t * a) (hu : ∀ i, 0 < 1 + t * h i) :
    ∑ i, w i * (1 + t * h i) * Real.log ((1 + t * h i) / (1 + t * a)) ≤
      t / c * ((∑ i, w i * (1 + t * h i) * h i) - (1 + t * a) * a) := by sorry

theorem quadratic {X : Type} [Fintype X] (p q : X → ℝ) (E : Set X) (n t V ε δ N : ℝ)
    (hn : 0 < n) (ht : t * V = 2 * δ) (hV : 0 < V) (hε : 0 < ε)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hN : 1 ≤ N) (hscale : 12 * N ^ 2 ≤ n * ε * δ ^ 2)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1)
    (hE : 1 / 2 ≤ mass q E) (hK : cost p q ≤ 2 * t * (n * t * V + 6 * N / ε)) :
    Real.exp (-20 * n * δ ^ 2 / V) / 4 ≤ mass p E := by sorry

end OccupationChallenge
