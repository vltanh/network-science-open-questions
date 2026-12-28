module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Mixing bounds from reduced words and finite spectral profiles

Local transitions and image counting give variation witnesses.
Products of face averages control a spectral dimension estimate.
Finite block and trace inequalities convert numerical certificates to distance bounds.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

-- BEGIN SHARED DEFINITIONS
/-- Coordinates of a turn on the outer layers of an axis. -/
abbrev Axis := Fin 4 × Fin 4

/-- The middle layer gives a diagonal in the frame of the centers. -/
def first (face : Bool) (z : Axis) : Bool :=
  decide (z ≠ (0, 0) ∧ (z.1 = 0 ∨ z.2 = 0 ∨ (face = false ∧ z.1 = z.2)))

/-- Multiplicities of returns, first-kind and second-kind neighbors. -/
def row (face : Bool) (z : Axis) : ℕ × ℕ × ℕ :=
  let s := (univ : Finset Axis).filter (fun v => first face v)
  (#(s.filter fun v => z + v = 0), #(s.filter fun v => first face (z + v)),
   #(s.filter fun v => z + v ≠ 0 ∧ ¬first face (z + v)))

/-- Inner product in real coordinates. -/
def ip {ι : Type} [Fintype ι] (f g : ι → ℝ) := ∑ i, f i * g i

/-- Projection onto the complement of the vectors fixed by one face. -/
def IsProjection {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ f g, ip f (D g) = ip (D f) (D g)

/-- The average over the three nonidentity powers of the turn. -/
def average {ι : Type} (D : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) :=
  fun i => u i - 4 / 3 * D u i

/-- One-face energy. -/
def cost {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) :=
  4 / 3 * ip (D u) (D u)

/-- Loss bound for a product at aggregate energy B. -/
def loss (B : ℝ) := 3 * B / (1 + 3 / 2 * B)

/-- Positive contribution of one sphere to the inverse rank bound. -/
def volume (s c H : ℝ) := max 0 (s - c * H) ^ 2 / s

/-- Quadratic form of a real matrix. -/
def form {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (u : ι → ℝ) :=
  ∑ i, ∑ j, A i j * u i * u j

/-- A scaled diagonal minus the matrix and its proposed Gram certificate. -/
def defect {ι : Type} (A G : ι → ι → ℝ) (i j : ι) :=
  (if i = j then (31 : ℝ) / 32 else 0) - A i j - G i j

/-- Aldous's distance threshold. -/
def threshold := 1 / (2 * Real.exp 1)

end CubeWalk
-- END SHARED DEFINITIONS

open CubeWalk

namespace CubeWalkChallenge

theorem axisTable (face : Bool) (z : Axis) (hz : z ≠ 0) :
    row face z = if face then (if first face z then (1, 2, 3) else (0, 2, 4))
      else (if first face z then (1, 4, 4) else (0, 6, 3)) := by sorry

theorem descent {W G : Type} (f : W → G) (r : W → ℕ) (A B E : Finset W)
    (h : ∀ x ∈ A, x ∉ B → ∃ y ∈ A, f y = f x ∧ r y < r x)
    (he : ∀ x ∈ E, ∃ y ∈ A, f y = f x) :
    E.image f ⊆ B.image f := by sorry

theorem imageTest {W G Ω : Type} [Fintype Ω] [Fintype G] (f : W → G)
    (x : Ω → W) (r : W → ℕ) (A B : Finset W) (E : Finset Ω)
    (h : ∀ u ∈ A, u ∉ B → ∃ v ∈ A, f v = f u ∧ r v < r u)
    (he : ∀ i ∈ E, ∃ v ∈ A, f v = f (x i)) :
    ∃ D : Finset G, (#E : ℝ) / Fintype.card Ω - (#B : ℝ) / Fintype.card G ≤
      (#(univ.filter fun i => f (x i) ∈ D) : ℝ) / Fintype.card Ω - (#D : ℝ) / Fintype.card G := by sorry

theorem cutoffs :
    threshold < 23 / 125 ∧
    (23 : ℝ) / 125 <
      (191066489698833079890104917534707 + 13299010058274443225256385563954) / 27^23 -
        1611804761036441301 / 43252003274489856000 ∧
    (23 : ℝ) / 125 <
      (5404214939153379157497247432704 + 36826717524924841716448018432) / 18^25 -
        1802463294373129352 / 43252003274489856000 := by sorry

theorem step {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) (h : IsProjection D)
    (f u : ι → ℝ) :
    ip (average D u) (average D u) ≤ ip u u ∧
      (ip f u - ip f (average D u)) ^ 2 ≤
        (3 / 2 * cost D f) * (ip u u - ip (average D u) (average D u)) := by sorry

theorem trajectory {ι : Type} [Fintype ι] (D : ℕ → (ι → ℝ) → ι → ℝ)
    (z : ℕ → ι → ℝ) (f : ι → ℝ) (n : ℕ) (B : ℝ) (hf : ip f f = 1)
    (hz : z 0 = f) (hd : ∀ i < n, IsProjection (D i))
    (hs : ∀ i < n, z (i+1) = average (D i) (z i))
    (hb : ∑ i ∈ range n, cost (D i) f ≤ B) :
    1 - ip f (z n) ≤ loss B := by sorry

theorem sphere {G W : Type} [Fintype W] (k : G → ℝ) (p : W → G)
    (S : Finset G) (H : ℝ) (hk : ∀ g, k g ≤ 1) (hp : S ⊆ univ.image p)
    (h : ∑ w, (1 - k (p w)) ≤ Fintype.card W * H) :
    volume (#S) (Fintype.card W) H ≤ ∑ g ∈ S, k g ^ 2 := by sorry

theorem profile {G I : Type} [Fintype G] [Fintype I] (k : G → ℝ)
    (S : I → Finset G) (W : I → Type) [∀ i, Fintype (W i)] (p : ∀ i, W i → G)
    (H : I → ℝ) (m : ℝ) (hm : 0 ≤ m) (hk : ∀ g, k g ≤ 1)
    (ht : m * ∑ g, k g ^ 2 = Fintype.card G)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hp : ∀ i, S i ⊆ univ.image (p i))
    (h : ∀ i, ∑ w, (1 - k (p i w)) ≤ Fintype.card (W i) * H i) :
    m * ∑ i, volume (#(S i)) (Fintype.card (W i)) (H i) ≤ Fintype.card G := by sorry

theorem orbit {ι : Type} (A : Finset ι) (mass : ι → ℕ) (h d m : ℕ)
    (ha : #A * h = 12) (hd : ∀ i ∈ A, d ≤ mass i)
    (hm : ∑ i ∈ A, mass i ≤ 12 * m) : d ≤ h * m := by sorry

theorem rounding (u : ℝ) (hu : u ≤ (1 + 5000 / 2^30 : ℝ)^100 - 1) :
    u ≤ 1 / 1000 := by sorry

theorem rows {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (u : ι → ℝ) (a : ℝ)
    (hs : ∀ i j, K i j = K j i) (hb : ∀ i, ∑ j, |K i j| ≤ a) :
    -a * ip u u ≤ form K u := by sorry

theorem enclosure {ι : Type} [Fintype ι] (F A G : ι → ι → ℝ) (u : ι → ℝ)
    (hg : 0 ≤ form G u)
    (hs : ∀ i j, defect A G i j = defect A G j i)
    (hb : ∀ i, ∑ j, |defect A G i j| ≤ 1 / 96)
    (he : form F u - form A u ≤ 1 / 1000 * ip u u) :
    form F u ≤ 197 / 200 * ip u u := by sorry

theorem powers (x : ℝ) (h : 0 ≤ x) (hu : x ≤ 2 / 3) :
    (1 - 3 / 2 * x) ^ 668 ≤ (1 - x) ^ 1000 := by sorry

theorem grid {ι : Type} [Fintype ι] (z : ι → ℝ) (t m : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, z i ≤ t 0) (hd : ∀ j < n, t (j+1) ≤ t j)
    (hm : ∀ j < n, (#(univ.filter fun i => t (j+1) < z i) : ℝ) ≤ m j) :
    ∑ i, z i ≤ Fintype.card ι * t n + ∑ j ∈ range n, m j * (t j - t (j+1)) := by sorry

theorem thresholdTest {ι : Type} [Fintype ι] (p : ι → ℝ)
    (h : (Fintype.card ι : ℝ) * ∑ i, (p i - 1 / Fintype.card ι) ^ 2 ≤ 133 / 1000) :
    (∑ i, |p i - 1 / Fintype.card ι|) / 2 < threshold := by sorry

end CubeWalkChallenge
