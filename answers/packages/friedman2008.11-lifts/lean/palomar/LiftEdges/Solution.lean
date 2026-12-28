module

public import LiftEdges.Main

public section
open Finset
open scoped Classical
open LiftEdges

namespace LiftEdgesChallenge

theorem margin (t k : ℝ) (ht : 0 < t) (hu : t < 1) (hk : k ≤ 2) :
    0 < (1-t)^2 ∧ (1-t)^2 ≤ 2 - (1 + (1-k)*t^2) - k*t := by
  exact LiftEdges.margin t k ht hu hk

theorem update {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A G : Matrix V V ℂ) (U : Matrix V I ℂ) (B : Matrix I V ℂ) (C : Matrix I I ℂ)
    (hg : A * G = 1) (hc : (1 + B * G * U) * C = 1) :
    (A + U * B) * (G - G * U * C * B * G) = 1 := by
  exact LiftEdges.update A G U B C hg hc

theorem projector {I : Type} [Fintype I] (a u : I → ℝ) (j : I)
    (h M : ℝ) (hh : 0 < h)
    (hm : ∑ i, u i ^ 2 * h / ((a i - a j)^2 + h^2) ≤ M) :
    u j ^ 2 ≤ M*h := by
  exact LiftEdges.projector a u j h M hh hm

theorem span {V : Type} (j : ℕ) (u : Fin j → V → ℝ) (c : Fin j → ℝ) (h : ℝ)
    (hu : ∀ i v, u i v ^ 2 ≤ h) (hc : en c = 1) (v : V) :
    (combine u c v)^2 ≤ j * h := by
  exact LiftEdges.span j u c h hu hc v

theorem motion {V : Type} [Fintype V] (A B : V → V → ℝ) (j : ℕ) (a b h : ℝ)
    (ha : edge A j a h) (hb : edge B j b h) :
    |a-b| ≤ size A B * (j*h) := by
  exact LiftEdges.motion A B j a b h ha hb

theorem residual {V : Type} [Fintype V] (p L g : V → ℝ) :
    error p L g = test p L L - 2*test p L g + test p g g := by
  exact LiftEdges.residual p L g

theorem tilt {V : Type} [Fintype V] (p L g z : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hz : ∀ i, |z i| ≤ 1) (b : ℝ) :
    |test p L z - b| ≤ Real.sqrt (error p L g) + |test p g z - b| := by
  exact LiftEdges.tilt p L g z hp hn hz b

theorem planting {V W : Type} [Fintype V] [Fintype W] (p L z : V → ℝ)
    (r : W → ℝ) (s t : W → V)
    (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, ∑ j, (if s j = i then r j else 0) = p i)
    (ht : ∀ i, ∑ j, (if t j = i then r j else 0) = p i * L i) :
    |test p L z - ∑ i, p i * z i| ≤ ∑ j, r j * |z (t j) - z (s j)| := by
  exact LiftEdges.planting p L z r s t hr hs ht

theorem square {V W : Type} [Fintype V] [Fintype W]
    (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ)
    (hd : ∀ y z, pair D y z = pair D z y) (ht : response B D T)
    (x : V → ℝ) (y : W → ℝ) :
    block A B D x y =
      pair A x x - pair B x (T x) + pair D (y - T x) (y - T x) := by
  exact LiftEdges.square A B D T hd ht x y

theorem elimination {V W : Type} [Fintype V] [Fintype W]
    (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ)
    (hd : ∀ y z, pair D y z = pair D z y) (ht : response B D T)
    (hn : ∀ y, 0 ≤ pair D y y) :
    (∀ x y, 0 ≤ block A B D x y) ↔ (∀ x, pair B x (T x) ≤ pair A x x) := by
  exact LiftEdges.elimination A B D T hd ht hn

theorem threshold (a b : ℝ) (hb : 0 < b) (C : Set ℝ) (r : ℝ)
    (hr : IsLUB C r) : (∀ x ∈ C, 0 ≤ a - b*x) ↔ b*r ≤ a := by
  exact LiftEdges.threshold a b hb C r hr

end LiftEdgesChallenge
