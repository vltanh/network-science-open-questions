module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Exterior bases in permutation traces

The analytic obstruction uses a continuation with scaled limits.
The spectral hypotheses for its application to permutation traces
are established in the manuscript. The auxiliary statements concern
the threshold, root location, compression and convergence estimates.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceBases

/-- First rank at which the maximum degree bound allows an exterior root. -/
def firstRank (q : ℕ) : ℕ := (q.sqrt + 1) / 2 + 1

/-- Polynomial times a geometric progression in the rising binomial basis. -/
def term (a b : ℂ) (h n : ℕ) : ℂ := a * ((n+h).choose h : ℂ) * b^n

/-- A finite polyexponential expansion at error scale s. -/
def Fits (s : ℝ) (g : ℕ → ℂ) : Prop :=
  ∃ (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ) (e : ℕ → ℂ) (C : ℝ) (p : ℕ),
    0 ≤ C ∧ (∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n) ∧
    ∀ n, g n = e n + ∑ i ∈ I, term (a i) (b i) (h i) n

/-- A common analytic continuation with nonzero scaled limits at reciprocal bases. -/
def Poles (s : ℝ) (g : ℕ → ℂ) (X : Set ℝ) : Prop :=
  ∃ (U : Set ℂ) (F : ℂ → ℂ), 0 ∈ U ∧ IsPreconnected U ∧ U ⊆ Metric.ball 0 (1/s) ∧
    AnalyticOnNhd ℂ F U ∧
    (∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => g n * z^n) (F z)) ∧
    ∀ x ∈ X, 0 < x ∧ (x:ℂ)⁻¹ ∈ Metric.ball 0 (1/s) ∧
      ∃ (z : ℕ → ℂ) (m : ℂ), (∀ n, z n ∈ U) ∧ Tendsto z atTop (𝓝 ((x:ℂ)⁻¹)) ∧
        m ≠ 0 ∧ Tendsto (fun n => (1 - (x:ℂ) * z n) * F (z n)) atTop (𝓝 m)

def den (I : Finset ℕ) (b : ℕ → ℂ) (h : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ I, (1 - b i * z)^(h i + 1)

def num (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ I, a i * den (I.erase i) b h z

/-- Points in X approach x from above. -/
def Across (X : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ X, x < y ∧ y < x + ε

/-- A right neighborhood of x contains no larger point of B. -/
def Gap (B : Set ℝ) (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ B, x < y → x + ε ≤ y

/-- Candidate bases S at rank n outside the spectrum B up to rank n−1. -/
def fresh (B S : ℕ → Set ℝ) (n : ℕ) : Set ℝ := S n \ B (n-1)

end TraceBases

open TraceBases

namespace TraceBasesChallenge

theorem threshold (p : ℕ) (hp : 2 ≤ p) :
    let q := 2*p-1
    let L := firstRank q
    2 ≤ L ∧ (2*L-3)^2 ≤ q ∧ q < (2*L-1)^2 ∧
    ((2*L-3)^2 = q ↔ ∃ j : ℕ, j^2 = q) ∧ (3 ≤ p → L < p) := by sorry

theorem reality (z : ℂ) (a b : ℝ) (hb : b < ‖z‖^2)
    (he : z^2 - (a:ℂ)*z + (b:ℂ) = 0) : z.im = 0 := by sorry

theorem compactification {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (T : Finset ι) (d : ι → ℕ) (l : ℕ → ι → ℕ)
    (z : ℕ → ℂ) (x : ℂ) (hx : ‖x‖ < 1) (hz : Tendsto z atTop (𝓝 x))
    (hf : ∀ i ∈ T, ∀ n, l n i = d i) (hu : ∀ i ∉ T, Tendsto (fun n => l n i) atTop atTop)
    (hr : ∀ n, (1 - H * Matrix.diagonal (fun i => z n ^ l n i)).det = 0) :
    (1 - H * Matrix.diagonal (fun i => if i ∈ T then x ^ d i else 0)).det = 0 := by sorry

theorem geometricTail (q u : ℝ) (p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^2 < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(2*n)) := by sorry

theorem chebyshev (q x : ℝ) (hq : 1 < q) (hx : q < x^2) :
    1 < (x^2-1)/(x^2-q) ∧
    ∀ z : ℝ, (1-z^2) = -(1-x*z)*(1-q/x*z)/q +
      (x^2-1)/(x^2-q)*(1-q/x*z) +
      ((q/x)^2-1)/((q/x)^2-q)*(1-x*z) := by sorry

theorem errorSeries (s : ℝ) (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (hs : 0 < s) (hc : 0 ≤ C)
    (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ Metric.ball (0:ℂ) (1/s), HasSum (fun n => e n * z^n) (E z) := by sorry

theorem termSeries (a b z : ℂ) (h : ℕ) (hz : ‖b*z‖ < 1) :
    HasSum (fun n => term a b h n * z^n) (a / (1-b*z)^(h+1)) := by sorry

theorem clearing (s : ℝ) (g : ℕ → ℂ) (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ)
    (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (U : Set ℂ) (F : ℂ → ℂ)
    (hs : 0 < s) (hc : 0 ≤ C) (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n)
    (hg : ∀ n, g n = e n + ∑ i ∈ I, term (a i) (b i) (h i) n)
    (h₀ : 0 ∈ U) (hu : IsPreconnected U) (hl : U ⊆ Metric.ball 0 (1/s))
    (ha : AnalyticOnNhd ℂ F U) (hf : ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => g n * z^n) (F z)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ U, den I b h z * F z = H z := by sorry

theorem finitePoles (s : ℝ) (g : ℕ → ℂ) (X : Set ℝ) (hs : 0 < s)
    (hf : Fits s g) (hp : Poles s g X) : X.Finite := by sorry

theorem exclude (X B : Set ℝ) (x : ℝ) (ha : Across X x) (hg : Gap B x) :
    (X \ B).Infinite := by sorry

theorem cascade (B S : ℕ → Set ℝ) (L n : ℕ) (hl : L < n)
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x) :
    (fresh B S n).Infinite := by sorry

theorem obstruction (s : ℝ) (g : ℕ → ℕ → ℂ) (B S : ℕ → Set ℝ) (L n : ℕ)
    (hs : 0 < s) (hl : L < n ∨ (n = L ∧ (fresh B S L).Infinite))
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x)
    (hp : Poles s (g n) (fresh B S n)) : ¬ Fits s (g n) := by sorry

theorem blocks (C : ℝ) (hc : 0 ≤ C) (J : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (hj : ∀ n, (J n).card ≤ 2^n) (hw : ∀ n, ∀ j ∈ J n, ‖w n j‖ ≤ C * (1/4:ℝ)^n) :
    Summable (fun n => ∑ j ∈ J n, ‖w n j‖) ∧ (∑' n, ∑ j ∈ J n, ‖w n j‖) ≤ 2*C := by sorry

end TraceBasesChallenge
