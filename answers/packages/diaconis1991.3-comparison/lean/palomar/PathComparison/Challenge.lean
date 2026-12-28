module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Comparing the canonical path constants

Rows refer to oriented edges, columns to underlying edges.
The sharp range concerns normalized profiles. The graphical
realization and the route constructions are in the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathComparison

/-- Directed incidences and underlying edges used by a demand. -/
def shared {P I F : Type} [Fintype P] (p : P → ℝ) (H : P → I → Prop)
    (path : P → Finset F) (i : I) (f : F) : ℝ :=
  ∑ q, if H q i ∧ f ∈ path q then p q else 0

def row {I F : Type} [Fintype F] (A : I → F → ℝ) (z : F → ℝ) (i : I) : ℝ :=
  ∑ f, A i f * z f

def scaled {I F : Type} (C : I → F → ℝ) (D : F → ℝ) (i : I) (f : F) : ℝ :=
  C i f / D f

def excess {I F : Type} [Fintype F] (A : I → F → ℝ) (i : I) : ℝ :=
  (∑ f, A i f) - 1

def slack {I F : Type} [Fintype F] (A : I → F → ℝ) (z : F → ℝ) (i : I) : ℝ :=
  ∑ f, A i f * (1 - z f)

def profile {F : Type} (z : F → ℝ) : Prop :=
  (∀ f, 0 < z f ∧ z f ≤ 1) ∧ ∃ f, z f = 1

def peak {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty v

def ratio {I F : Type} [Fintype F] [Fintype I] [Nonempty I]
    (A : I → F → ℝ) (z : F → ℝ) : ℝ :=
  peak (row A z)

/-- Concentrate the profile on a specified column. -/
def focus {F : Type} (f : F) (t : ℝ) (g : F) : ℝ :=
  if g = f then 1 else t

/-- Maximum in a column over directed rows. -/
def column {I F : Type} [Fintype I] [Nonempty I] (A : I → F → ℝ) (f : F) : ℝ :=
  peak (fun i => A i f)

end PathComparison

open PathComparison

namespace PathComparisonChallenge

theorem loads {P I F : Type} [Fintype P] [Fintype F]
    (p : P → ℝ) (H : P → I → Prop) (path : P → Finset F) (r : F → ℝ) (i : I) :
    row (shared p H path) r i =
      ∑ q, if H q i then p q * ∑ f ∈ path q, r f else 0 := by sorry

theorem comparison {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (C : I → F → ℝ) (D r : F → ℝ) (hD : ∀ f, 0 < D f) (hr : ∀ f, 0 < r f) :
    let K := peak (fun f => D f * r f)
    let z := fun f => D f * r f / K
    profile z ∧ peak (row C r) / K = ratio (scaled C D) z ∧
      (peak (row C r) < K ↔ ∀ i, excess (scaled C D) i < slack (scaled C D) z i) ∧
      (K < peak (row C r) ↔ ∃ i, slack (scaled C D) z i < excess (scaled C D) i) := by sorry

theorem realize {F : Type} [Fintype F] [Nonempty F] (D z : F → ℝ) (b : ℝ)
    (hD : ∀ f, 0 < D f) (hz : profile z) (hb : 0 < b) :
    ∃ Q : F → ℝ, (∀ f, 0 < Q f ∧ Q f ≤ b) ∧
      ∀ f, D f * (Q f)⁻¹ / peak (fun g => D g * (Q g)⁻¹) = z f := by sorry

theorem upperBound {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) :
    IsGreatest {s : ℝ | ∃ z, profile z ∧ ratio A z = s} (peak (fun i => ∑ f, A i f)) := by sorry

theorem lowerBound {I F : Type} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (A : I → F → ℝ) (ha : ∀ i f, 0 ≤ A i f) (m : ℝ) (hm : IsLeast (Set.range (column A)) m) :
    IsGLB {s : ℝ | ∃ z, profile z ∧ ratio A z = s} m ∧
      ((∃ z, profile z ∧ ratio A z = m) ↔
        ∃ f, column A f = m ∧ ∀ i, A i f = m → ∀ g, g ≠ f → A i g = 0) := by sorry

theorem strictColumn {I : Type} [Fintype I] [Nonempty I] (c : I → ℝ)
    (a b : I) (D u v p : ℝ) (hp : 0 < p) (hu : 2*p ≤ u) (hD : D = max u v)
    (ha : c a + p ≤ u) (hb : c b < v ∨ v < u ∧ c b ≤ v)
    (ho : ∀ i, i ≠ a → i ≠ b → 2*c i ≤ u+v ∧ (2*c i = u+v → min u v = 0)) :
    peak (fun i => c i / D) < 1 := by sorry

theorem pairedMin {F : Type} [Fintype F] [Nonempty F] (C : F → F → ℝ)
    (D : F → ℝ) (hD : ∀ f, 0 < D f) (hc : ∀ i f, C i f ≤ C f f) :
    ∀ f, column (scaled C D) f = C f f / D f := by sorry

theorem regular {F : Type} [Fintype F] [Nonempty F] (C : F → F → ℝ) (D : F → ℝ)
    (hp : ∀ f, 0 < D f) (hd : ∀ i, ∑ f, C i f = D i)
    (hc : ∀ i f, C i f = C f i) (hn : ∀ i f, 0 ≤ C i f) :
    (∀ z, profile z → ratio (scaled C D) z ≤ 1) ↔
      ∀ i f, 0 < C i f → D i = D f := by sorry

theorem sparseRow {F : Type} [Fintype F] (a : F → ℝ) (e : F) (s : Finset F)
    (ha : a e ≤ 1) (hs : e ∉ s) (hb : ∀ f ∈ s, a f ≤ 1/2)
    (hz : ∀ f, f ≠ e → f ∉ s → a f = 0) :
    ∑ f, a f ≤ 1 + (s.card:ℝ)/2 := by sorry

theorem denseRow {F : Type} [Fintype F] (a : F → ℝ) (s : Finset F) (c : ℝ)
    (hs : ∀ f ∈ s, a f ≤ 1) (hb : ∀ f ∈ sᶜ, a f ≤ c/4) :
    ∑ f, a f ≤ s.card + ((Fintype.card F:ℝ) - s.card) * (c/4) := by sorry

end PathComparisonChallenge
