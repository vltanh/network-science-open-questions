module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TailCut

/-- Total squared projections of class indicators onto mode i. -/
def mass {V K I : Type} [Fintype V] [Fintype K]
    (U : V → I → ℝ) (P : V → K) (i : I) : ℝ :=
  ∑ h : K, (∑ v : V, if P v = h then U v i else 0)^2

/-- Sum of all entries within classes, counting ordered pairs. -/
def traceCost {V K : Type} [Fintype V] (Q : V → V → ℝ) (P : V → K) : ℝ :=
  ∑ v : V, ∑ w : V, if P v = P w then Q v w else 0

/-- Kernel with specified eigenvalues and columns. -/
def spectral {V I : Type} [Fintype I] (U : V → I → ℝ) (l : I → ℝ) (v w : V) : ℝ :=
  ∑ i : I, l i * U v i * U w i

/-- Weighted sum over all modes. -/
def energy {I : Type} [Fintype I] (l z : I → ℝ) : ℝ := ∑ i, l i * z i

/-- Missing eigenvalues filled by a common value. -/
def filled {I : Type} (s : Finset I) (l : I → ℝ) (H : ℝ) : I → ℝ :=
  fun i => if i ∈ s then l i else H

/-- Truncated max-sum score. -/
def score {I : Type} (s : Finset I) (l z : I → ℝ) (H : ℝ) : ℝ :=
  ∑ i ∈ s, (H-l i)*z i

/-- Tail accounting for the tree with p leaves on the first hub.
The selected side omits the first hub. -/
structure Profile where
  second : Bool
  left : ℕ
  right : ℕ
  tail : ℕ
  breaks : ℕ

/-- Number of leaves on the first hub. -/
def large (q : ℕ) : ℕ := 400*q^3

/-- Necessary conditions for a balanced cut. The right leaves include
the start of the path and the tail excludes that starting leaf. -/
def feasible (q : ℕ) (s : Profile) : Prop :=
  s.left + s.right + s.tail + (if s.second then 1 else 0) = large q + 1 ∧
  s.left ≤ large q ∧ s.right ≤ q ∧ s.tail ≤ large q - q ∧
  (s.right = 0 → 0 < s.tail → 0 < s.breaks)

/-- Ordinary crossing edges, each charged once. -/
def cut (q : ℕ) (s : Profile) : ℕ :=
  s.left + s.breaks + (if s.second then 1 + (q-s.right) else s.right)

/-- Cost under the penultimate mode correction. -/
def treeScore (q : ℕ) (s : Profile) (B G e : ℝ) : ℝ :=
  cut q s + G*((if s.second then 1 else 0) - s.right*B + e)^2

/-- The tail and q+1 leaves of the first hub. -/
def trial (q : ℕ) : Profile := ⟨false,q+1,0,large q-q,1⟩

end TailCut
-- END SHARED DEFINITIONS

open TailCut
open scoped Classical

namespace TailCutChallenge

theorem traceIdentity {V K I : Type} [Fintype V] [Fintype K] [Fintype I]
    (U : V → I → ℝ) (P : V → K) (l : I → ℝ) :
    energy l (mass U P) = traceCost (spectral U l) P := by sorry

theorem scoreIdentity {V K I : Type} [Fintype V] [Fintype K] [Fintype I]
    (U : V → I → ℝ) (P : V → K) (l : I → ℝ) (s : Finset I) (H : ℝ)
    (ho : ∀ v w, spectral U (fun _ => 1) v w = if v = w then 1 else 0) :
    energy (filled s l H) (mass U P) + score s l (mass U P) H =
      H * Fintype.card V := by sorry

theorem bracket {I : Type} [Fintype I] (l z : I → ℝ) (s t : Finset I)
    (hst : s ⊆ t) (hz : ∀ i, 0 ≤ z i) (a b H : ℝ) (hab : a ≤ b)
    (hs : ∀ i ∉ s, a ≤ l i ∧ l i ≤ H) (ht : ∀ i ∉ t, b ≤ l i) :
    energy (filled s l a) z ≤ energy (filled t l b) z ∧
    energy (filled t l b) z ≤ energy l z ∧
    energy l z ≤ energy (filled t l H) z ∧
    energy (filled t l H) z ≤ energy (filled s l H) z := by sorry

theorem approximation {I : Type} [Fintype I] (l x y : I → ℝ) (s : Finset I)
    (a b H : ℝ) (ha : 0 < a) (hh : 0 < H) (hab : a ≤ b)
    (hl : ∀ i, 0 ≤ l i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i ∉ s, a ≤ l i ∧ l i ≤ b)
    (opt : energy (filled s l H) x ≤ energy (filled s l H) y) :
    min a H * energy l x ≤ max b H * energy l y := by sorry

theorem support {I : Type} [Fintype I] (z : I → ℝ) (a b : ℝ) (hab : a ≤ b) :
    IsGreatest {y : ℝ | ∃ u : I → ℝ, (∀ i, a ≤ u i ∧ u i ≤ b) ∧
      y = ∑ i, (u i-a)*z i} ((b-a)*∑ i, max (z i) 0) := by sorry

theorem leafEquality {I : Type} [Fintype I] (x : ℝ) (y w : I → ℝ) (m h : ℝ)
    (hx : 0 ≤ x) (hy : ∀ i, 0 ≤ y i) (hh : 0 < h) (hw : ∀ i, w i < h)
    (budget : x + ∑ i, y i ≤ m)
    (best : h*m ≤ h*x + ∑ i, w i*y i) : x = m := by sorry

theorem pathError {I : Type} [Fintype I] (R : I → I → ℝ) (w e : I → ℝ)
    (l : ℝ) (hl : 4 < l) (he : ∑ i, |e i| = 1)
    (hr : ∀ j, ∑ i, |R i j| ≤ 4)
    (hw : ∀ i, l*w i = (∑ j, R i j*w j) - e i) :
    ∑ i, |w i + e i/l| ≤ 4/(l*(l-4)) := by sorry

theorem parameters (q l H N : ℝ) (hq : 100000 ≤ q)
    (hl : q+7/4 ≤ l) (hu : l ≤ q+6)
    (hH : 400*q^3+1 ≤ H) (hb : H ≤ 1200*q^3)
    (hn : 1 ≤ N) (hN : N ≤ 4) :
    1/(2*q) ≤ 1/(l-1) ∧ 1/(l-1) ≤ 1/(q+3/4) ∧
    80*q^3 ≤ (H-l)/N ∧ (H-l)/N ≤ 1200*q^3 := by sorry

theorem barrier (q : ℕ) (hq : 100000 ≤ q) (s : Profile) (hs : feasible q s)
    (B G e : ℝ) (hb : 1/(2*q:ℝ) ≤ B) (hu : B ≤ 1/((q:ℝ)+3/4))
    (hg : 80*(q:ℝ)^3 ≤ G) (he : |e| ≤ 8/(q:ℝ)^2) (hc : cut q s ≤ q+1) :
    5*(q:ℝ) ≤ treeScore q s B G e := by sorry

theorem treeOptimum (q : ℕ) (hq : 100000 ≤ q) (s : Profile) (hs : feasible q s)
    (B G e z : ℝ) (hb : 1/(2*q:ℝ) ≤ B) (hu : B ≤ 1/((q:ℝ)+3/4))
    (hg : 80*(q:ℝ)^3 ≤ G) (hG : G ≤ 1200*(q:ℝ)^3)
    (he : cut q s ≤ q+2 → |e| ≤ 8/(q:ℝ)^2) (hz : |z| ≤ 8/(q:ℝ)^2)
    (opt : treeScore q s B G e ≤ treeScore q (trial q) B G z) :
    cut q s = q+2 := by sorry

theorem expansion (q p m C B G e δ : ℝ) (hq : 100000 ≤ q) (hp : p = (10*q)^4)
    (hδ : 0 < δ) (hm : 0 ≤ m) (hC : m ≤ C) (hex : C ≥ δ*q*m*(1-m/p))
    (hb : 1/(2*q) ≤ B) (hu : B ≤ 1/(q+3/4)) (hg : p/5 ≤ G)
    (h : Bool) (j : ℝ) (hj : j ≤ q)
    (bal : h = false → q+1 ≤ m+j)
    (he : m < q/2 → |e| ≤ 8/q^2)
    (opt : C + G*((if h then 1 else 0) - j*B + e)^2 ≤ q^2) :
    min 1 (δ/4) * q^2 ≤ C := by sorry

end TailCutChallenge
