module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Correlation dynamics for antipodal data

The Pearson orbit starts at the first correlation matrix of rectangular
data with nonconstant columns. Opposite columns paired by a permutation
guarantee convergence. The limiting sign patterns are recognized by a
strict inequality at a finite iterate. Balanced signs admit a sharp
one-step lower bound for ordinary Pearson inputs.
-/

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace PairedConcor

variable {D I : Type} [Fintype D] [Fintype I]

/-- Inner product of columns. -/
def cross (X : Matrix D I ℝ) (i j : I) : ℝ := ∑ k, X k i * X k j

/-- Squared column norm. -/
def mass (X : Matrix D I ℝ) (i : I) : ℝ := cross X i i

/-- Gram matrix of the columns after normalization. -/
def cosine (X : Matrix D I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => cross X i j / (√(mass X i) * √(mass X j))

/-- Subtract the mean of each column. -/
def center (X : Matrix D I ℝ) : Matrix D I ℝ :=
  Matrix.of fun k i => X k i - (∑ l, X l i) / Fintype.card D

/-- Pearson correlations of the columns. -/
def pearson (X : Matrix D I ℝ) : Matrix I I ℝ := cosine (center X)

/-- Every Pearson denominator is positive. -/
def Valid (X : Matrix D I ℝ) : Prop := ∀ i, 0 < mass (center X) i

/-- A real correlation matrix. -/
def Corr (R : Matrix I I ℝ) : Prop := R.PosSemidef ∧ ∀ i, R i i = 1

/-- The permutation sends each column to its negative. -/
def Paired (R : Matrix I I ℝ) (p : Equiv.Perm I) : Prop := ∀ k i, R k (p i) = -R k i

/-- Zero column sums. -/
def Centered (R : Matrix I I ℝ) : Prop := ∀ i, ∑ k, R k i = 0

/-- The frame potential. -/
def energy (R : Matrix I I ℝ) : ℝ := ∑ i, mass R i

/-- The matrix identity characterizing stationary correlations for cosine iteration. -/
def Stationary (R : Matrix I I ℝ) : Prop :=
  ∀ i j, cross R i j = mass R i * R i j

/-- Entrywise convergence with a common geometric error bound. -/
def Geometric (A : ℕ → Matrix I I ℝ) (S : Matrix I I ℝ) : Prop :=
  (∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 (S i j))) ∧
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ t i j, |A t i j - S i j| ≤ C * r ^ t

/-- A sign vector represented in real coordinates. -/
def Signs (s : I → ℝ) : Prop := ∀ i, s i ^ 2 = 1

/-- Outer product of a sign vector. -/
def pattern (s : I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => s i * s j

/-- Correlations of the positive and negative coordinate vectors. -/
def axes (J : Type) [DecidableEq J] : Matrix (J × Bool) (J × Bool) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then (if i.2 = j.2 then 1 else -1) else 0

/-- Sharp signed lower bound for a balanced Pearson step when
the input lower bound d satisfies 0 < d ≤ 1 and 7d² + 10d ≥ 1. -/
def balancedFloor (d : ℝ) : ℝ :=
  min (2*d / (1 + d^2)) ((7*d^2 + 10*d - 1) / (11*d^2 + 2*d + 3))

end PairedConcor

open PairedConcor

namespace PairedConcorChallenge

variable {D I : Type} [Fintype D] [Fintype I]

theorem stationary_iff {R : Matrix I I ℝ} (h : Corr R) :
    cosine R = R ↔ Stationary R := by sorry

theorem cosine_convergence {R : Matrix I I ℝ} (h : Corr R) :
    ∃ S, Corr S ∧ Stationary S ∧ Geometric (fun t => cosine^[t] R) S := by sorry

theorem cosine_sign [Nonempty I] {R : Matrix I I ℝ} (h : Corr R) {s : I → ℝ} (hs : Signs s) :
    Geometric (fun t => cosine^[t] R) (pattern s) ↔
      ∃ t : ℕ, ∀ i j, 0 < s i * s j * (cosine^[t] R) i j := by sorry

theorem centered_convergence {R : Matrix I I ℝ} (h : Corr R)
    (hc : ∀ t : ℕ, Centered (pearson^[t] R)) :
    (∀ t : ℕ, Valid (pearson^[t] R)) ∧
      ∃ S, Corr S ∧ Centered S ∧ Stationary S ∧ pearson S = S ∧
        Geometric (fun t => pearson^[t] R) S := by sorry

theorem paired_convergence {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) :
    (∀ t : ℕ, Valid (pearson^[t] (pearson X))) ∧
      ∃ S, Corr S ∧ Paired S p ∧ Stationary S ∧ pearson S = S ∧
        Geometric (fun t => pearson^[t] (pearson X)) S := by sorry

theorem paired_sign [Nonempty I] {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s) :
    Geometric (fun t => pearson^[t] (pearson X)) (pattern s) ↔
      ∃ t : ℕ, ∀ i j, 0 < s i * s j * (pearson^[t] (pearson X)) i j := by sorry

theorem paired_blocks {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s)
    (hl : Geometric (fun t => pearson^[t] (pearson X)) (pattern s)) :
    (∀ i, s (p i) = -s i) ∧ ∑ i, s i = 0 := by sorry

theorem paired_rate {X : Matrix D I ℝ} (h : Valid X)
    {p : Equiv.Perm I} (hp : Paired (pearson X) p) {s : I → ℝ} (hs : Signs s) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hl : ∀ i j, 1 - e ≤ s i * s j * pearson X i j) (t : ℕ) (i j : I) :
    1 - e ^ (2 ^ t : ℕ) ≤ s i * s j * (pearson^[t] (pearson X)) i j := by sorry

theorem orthogonal_pairs (J : Type) [Fintype J] [DecidableEq J] [Nontrivial J] :
    Valid (axes J) ∧ pearson (axes J) = axes J ∧ (∃ p, Paired (axes J) p) ∧
      ¬ ∃ s, Signs s ∧ axes J = pattern s := by sorry

theorem balanced_step [Nonempty I] {R : Matrix I I ℝ} (h : Corr R)
    {s : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hg : 0 ≤ 7*d^2 + 10*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    Valid R ∧ ∀ i j, balancedFloor d ≤ s i * s j * pearson R i j := by sorry

theorem balanced_convergence [Nonempty I] {R : Matrix I I ℝ} (h : Corr R)
    {s : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hg : 0 < 11*d^2 + 6*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    (∀ t : ℕ, Valid (pearson^[t] R)) ∧ Geometric (fun t => pearson^[t] R) (pattern s) := by sorry

theorem balanced_sharp {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ),
      Corr R ∧ Valid R ∧ Signs s ∧ (∑ i, s i = 0) ∧
      (∀ i j, d ≤ s i * s j * R i j) ∧ s 0 * s 1 * pearson R 0 1 = balancedFloor d := by sorry

theorem balanced_obstruction {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (hg : 11*d^2 + 6*d - 1 < 0) :
    ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ),
      Corr R ∧ Valid R ∧ Signs s ∧ (∑ i, s i = 0) ∧
      (∀ i j, d ≤ s i * s j * R i j) ∧ s 0 * s 1 * pearson R 0 1 < d := by sorry

theorem balanced_boundary [Nonempty I] {R : Matrix I I ℝ} (h : Corr R)
    {s : I → ℝ} (hs : Signs s) (hb : ∑ i, s i = 0)
    {d : ℝ} (hd : 0 < d) (hu : d < 1) (hg : 0 ≤ 11*d^2 + 6*d - 1)
    (hl : ∀ i j, d ≤ s i * s j * R i j) :
    (∀ i j, d < s i * s j * pearson (pearson R) i j) ∧
      (∀ t : ℕ, Valid (pearson^[t] R)) ∧ Geometric (fun t => pearson^[t] R) (pattern s) := by sorry

end PairedConcorChallenge
