module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarGap

/-- Weight of a particular star configuration with a open and b closed ports. -/
def weight (a b : ℕ) (r s : ℝ) : ℝ := r^a * (1-r)^b - s * (-1)^a

/-- Total mass with a ports forced open, b forced closed and n free. -/
def cyl (a b n : ℕ) (r s : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * weight (a+k) (b+(n-k)) r s

/-- Inclusion and exclusion for hitting the source and target groups. -/
def joinMass (a b c : ℕ) (r s : ℝ) : ℝ :=
  1 - cyl 0 a (b+c) r s - cyl 0 b (a+c) r s + cyl 0 (a+b) c r s

/-- Weighted mixture of normalized path indicators. -/
def mix {I Ω : Type} [Fintype I] (μ : I → ℝ) (Y : I → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, μ i * Y i x

end StarGap
-- END SHARED DEFINITIONS

open StarGap
open scoped Classical

namespace StarGapChallenge

theorem atoms (a b d : ℕ) (r s h : ℝ) (ha : a+b ≤ d)
    (hh : 0 < h) (hr : h ≤ r) (hr' : h ≤ 1-r) (hs : 0 ≤ s) (hs' : s ≤ h^d / 2) :
    h^d / 2 ≤ weight a b r s := by sorry

theorem cylinder (a b n : ℕ) (r s : ℝ) :
    cyl a b n r s = r^a * (1-r)^b - if n = 0 then s * (-1)^a else 0 := by sorry

theorem ports (a b c : ℕ) (r s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    joinMass a b c r s = (1-(1-r)^a) * (1-(1-r)^b) - if c = 0 then s else 0 := by sorry

theorem localBound (a b c : ℕ) (r t s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1) :
    joinMass a b c t s - joinMass a b c r 0 ≤
      ((a:ℝ)+b) * (t-r) - if c = 0 then s else 0 := by sorry

theorem comparison {I : Type} (A : Finset I) (w : I → ℝ) (a b c : I → ℕ)
    (r t s L D : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ D)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hw' : ∑ i ∈ A, w i ≤ 1)
    (ha : ∀ i ∈ A, 0 < a i) (hb : ∀ i ∈ A, 0 < b i)
    (hD : ∀ i ∈ A, (a i : ℝ)+b i ≤ D)
    (hf : A.Nonempty → ∃ i ∈ A, c i = 0 ∧ L ≤ w i)
    (hl : D * (t-r) ≤ L * s) :
    ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) t s ≤
      ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) r 0 := by sorry

theorem cylinders {J : Type} (S : Finset J) (m n : J → ℕ) (r s : ℝ)
    (hs : 0 ≤ s) (hk : ∀ j ∈ S, m j ≤ 4)
    (hd : ∀ j ∈ S, 4 ≤ m j + n j)
    (hp : ∀ j ∈ S, 0 ≤ cyl (m j) 0 (n j) r s) :
    (∏ j ∈ S, cyl (m j) 0 (n j) r s) ≤ r^(∑ j ∈ S, m j) ∧
    ((∀ j ∈ S, m j < 4) → (∏ j ∈ S, cyl (m j) 0 (n j) r s) = r^(∑ j ∈ S, m j)) := by sorry

theorem overlap (r z : ℝ) (i j k e : ℕ) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ≤ r ^ k) (he : i+j ≤ k+2*e) :
    z / (r^i * r^j) ≤ (1/(r^2))^e := by sorry

theorem mixture {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j) :
    (∑ x, w x * mix μ Y x) = 1 ∧
    (∑ x, w x * (mix μ Y x)^2) ≤ ∑ i, ∑ j, μ i * μ j * K i j := by sorry

theorem threshold {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (A : Finset Ω) (C : ℝ) (P : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j)
    (ha : ∀ x ∉ A, ∀ i, Y i x = 0) (hc : 0 < C)
    (hc' : ∑ i, ∑ j, μ i * μ j * K i j ≤ C)
    (hp : ∑ x ∈ A, w x = P n) (hs : ∀ l < n, P (l+1) ≤ P l) :
    1 ≤ C * P 0 := by sorry

end StarGapChallenge
