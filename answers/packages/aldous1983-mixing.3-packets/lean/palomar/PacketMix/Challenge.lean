module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PacketMix

/-- Reversal on each side of the cut b in the interval [i,j]. -/
def packet (i j b x : ℕ) : ℕ :=
  if x < i ∨ j < x then x else if x ≤ b then i + b - x else b + 1 + j - x

def rotate (i j x : ℕ) : ℕ :=
  if x < i ∨ j < x then x else if x = j then i else x + 1

def swap (i j x : ℕ) : ℕ :=
  if x = i then j else if x = j then i else x

def hell (x y : ℝ) : ℝ := (Real.sqrt x - Real.sqrt y) ^ 2

def cost (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

def js (x y : ℝ) : ℝ := (cost x ((x+y)/2) + cost y ((x+y)/2)) / 2

/-- The card separation and the initial length scale are in mean packet lengths. -/
def potential (r x : ℝ) : ℝ :=
  x + (1 - Real.exp (-x/2)) + r * (1 - Real.exp (-x/r))

def down (z : ℝ) : ℝ := max (-z) 0

end PacketMix
-- END SHARED DEFINITIONS

open PacketMix
open scoped Classical

namespace PacketMixChallenge

theorem slide (i j b x : ℕ) (hi : i ≤ b) (hj : b + 1 < j) :
    packet i j (b+1) (packet i j b x) = rotate i j x := by sorry

theorem exchange (i j x : ℕ) (h : i < j) :
    rotate (i+1) j (swap i j x) = rotate i j x := by sorry

theorem swap_cost (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hell x y / 4 ≤ js x y ∧ js x y ≤ hell x y := by sorry

theorem projection {V : Type} [Fintype V] (p q : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    hell (∑ i, p i) (∑ i, q i) ≤ ∑ i, hell (p i) (q i) := by sorry

theorem uniform_cost (x n : ℝ) (hn : 1 ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    cost x (1/n) ≤ (9 + 4 * Real.log n) * hell x (1/n) := by sorry

theorem marginal {V : Type} [Fintype V] [Nonempty V] (p : V → V → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hr : ∀ i, ∑ x, p i x = 1)
    (hc : ∀ x, ∑ i, p i x = 1) (j : V) :
    let n : ℝ := Fintype.card V
    n * (∑ x, p j x * Real.log (p j x / (1/n))) ≤
      (9 + 4 * Real.log n) * ∑ i, ∑ x, hell (p j x) (p i x) := by sorry

theorem convexity {V : Type} [Fintype V] (p x y : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    js (∑ i, p i*x i) (∑ i, p i*y i) ≤ ∑ i, p i * js (x i) (y i) := by sorry

theorem thinning {I V : Type} [DecidableEq I] [Fintype V] (G : Finset I → ℝ)
    (M : V → Finset I) (p : V → ℝ) (a : ℝ) (A : Finset I)
    (h₀ : G ∅ = 0) (hp : ∀ i, 0 ≤ p i) (hm : Monotone G)
    (h : ∀ B C : Finset I, B ⊆ C → ∀ i, i ∉ C →
      G (insert i C) - G C ≤ G (insert i B) - G B)
    (ha : ∀ i, a ≤ ∑ v, if i ∈ M v then p v else 0) :
    a * G A ≤ (∑ v, p v * G (A ∩ M v)) ∧ G A ≤ ∑ i ∈ A, G {i} := by sorry

theorem drift {V : Type} [Fintype V] (p z : V → ℝ) (r x a : ℝ)
    (hr : 1 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i)
    (hu : 3 * (∑ i, p i * z i) ≤ a * Real.exp (-x/2))
    (hd : 16 * a ≤ ∑ i, p i * down (z i) ^ 2) :
    ∑ i, p i * (potential r (x + z i) - potential r x) ≤
      -(a/r) * Real.exp (-x/r) := by sorry

theorem occupation {V : Type} [Fintype V] (p : V → ℝ) (X : ℕ → V → ℝ)
    (v : ℕ → ℝ) (T : ℕ) (r a C : ℝ) (hr : 1 ≤ r) (ha : 0 < a) (hC : 0 ≤ C)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hx : ∀ t i, 0 ≤ X t i)
    (h₀ : ∀ i, X 0 i ≤ r) (hv : ∀ t, 0 ≤ v t)
    (hT : (3+C) * r^2 < a * Real.exp (-(3+C)) * T)
    (hd : ∀ t < T, (∑ i, p i * (potential r (X (t+1) i) - potential r (X t i))) ≤
      C * v t - (a/r) * ∑ i, p i * Real.exp (-X t i / r)) :
    r ≤ ∑ t ∈ range T, v t := by sorry

theorem contraction {V : Type} [Fintype V] (D : ℕ → ℝ) (b : V → ℝ) (T : V → ℕ)
    (L : ℕ) (hb : ∀ i, 0 ≤ b i) (hD : ∀ s, 0 ≤ D s) (hm : Antitone D)
    (h : ∀ s, D s ≤ ∑ i, b i * (D s - D (s + T i))) :
    L * D L ≤ (∑ i, b i * T i) * D 0 := by sorry

theorem iteration {V : Type} [Fintype V] (D : ℕ → ℝ) (b : V → ℝ) (T : V → ℕ)
    (L k : ℕ) (hb : ∀ i, 0 ≤ b i) (hD : ∀ s, 0 ≤ D s) (hm : Antitone D)
    (h : ∀ s, D s ≤ ∑ i, b i * (D s - D (s + T i)))
    (hL : 0 < L) (hB : 2 * (∑ i, b i * T i) ≤ L) :
    2 ^ k * D (k*L) ≤ D 0 := by sorry

theorem decay {V : Type} [Fintype V] (D : ℕ → ℝ) (T : V → ℕ) (J : V → ℕ → ℝ)
    (A K : ℝ) (L k : ℕ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hD : ∀ s, 0 ≤ D s) (hm : Antitone D) (ht : ∀ i, 0 < T i)
    (hd : ∀ s, D s ≤ A * ∑ i, J i s)
    (h : ∀ i s, T i * J i s ≤ ∑ t ∈ range (T i),
      (D s - D (s+t) + K * (D (s+t) - D (s+t+1))))
    (hL : 0 < L) (hB : 2 * A * (∑ i, ((T i : ℝ) + K)) ≤ L) :
    2 ^ k * D (k*L) ≤ D 0 := by sorry

end PacketMixChallenge
