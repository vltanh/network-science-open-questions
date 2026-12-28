module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# The square-root terms in Hashimoto traces of random covers

The formal results concern the geometry of the expansion, its extremal
coefficients, the parity split, and the analytic obstruction assuming
a family of nonzero pole limits. The graph and tour identifications
are manuscript arguments.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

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

/-- Candidate bases S at order n outside the spectrum B up to order n−1. -/
def fresh (B S : ℕ → Set ℝ) (n : ℕ) : Set ℝ := S n \ B (n-1)

/-- The base-dependent coefficient in the leading term. -/
def scale (D d q : ℝ) := (d-2)^2/(q*d*D)

/-- The odd part of the one-lap trace factor evaluated at the edge. -/
def oddFactor (q x : ℂ) := q*x/(q-x^2)

/-- Term in the absolutely convergent sum over odd lengths. -/
def oddTail (q : ℝ) (t : ℕ → ℝ) (n : ℕ) :=
  t (2*n+1)/(q^n * (q^(2*n+1)-1))

end HashimotoEdge

open HashimotoEdge

namespace HashimotoEdgeChallenge

theorem reality (z : ℂ) (a b : ℝ) (hb : b < ‖z‖^2)
    (he : z^2 - (a:ℂ)*z + (b:ℂ) = 0) : z.im = 0 := by sorry

theorem compactification {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (T : Finset ι) (d : ι → ℕ) (l : ℕ → ι → ℕ)
    (z : ℕ → ℂ) (x : ℂ) (hx : ‖x‖ < 1) (hz : Tendsto z atTop (𝓝 x))
    (hf : ∀ i ∈ T, ∀ n, l n i = d i) (hu : ∀ i ∉ T, Tendsto (fun n => l n i) atTop atTop)
    (hr : ∀ n, (1 - H * Matrix.diagonal (fun i => z n ^ l n i)).det = 0) :
    (1 - H * Matrix.diagonal (fun i => if i ∈ T then x ^ d i else 0)).det = 0 := by sorry

theorem geometricTail (q u : ℝ) (a p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^a < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(a*n)) := by sorry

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

theorem strong (x y : ℂ) (q : ℝ) (hxy : x*y = (q:ℂ))
    (hq : 0 < q) (hx : ‖x‖ < Real.sqrt q) : Real.sqrt q < ‖y‖ := by sorry

theorem positions (r h v e : ℕ) (hd : 3*v+h ≤ 2*e) (hr : e = r+v) :
    v+h ≤ 2*r ∧ e+h ≤ 3*r ∧ (e+h = 3*r ↔ 3*v+h = 2*e) := by sorry

theorem residual {ι : Type} (I : Finset ι) (c : ι → ℝ) (u : ℝ)
    (a l m : ℕ) (v : ι → ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : m ≤ l) (hc : ∀ i ∈ I, 0 ≤ c i) (hv : ∀ i ∈ I, a ≤ v i) :
    (∑ i ∈ I, c i * u^(v i * l)) ≤
       u^(a * (l-m)) * ∑ i ∈ I, c i * u^(v i * m) := by sorry

theorem parity (s a b : ℂ) (h m : ℕ) :
    term a s h (2*m) + term b (-s) h (2*m) =
      (a+b) * (((2*m+h).choose h):ℂ) * (s^2)^m ∧
    term a s h (2*m+1) + term b (-s) h (2*m+1) =
      s*(a-b) * (((2*m+1+h).choose h):ℂ) * (s^2)^m := by sorry

theorem pairedSeries (q z : ℂ) (h : ℕ) (hz : ‖q*z^2‖ < 1) :
    HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m)) (1/(1-q*z^2)^(h+1)) ∧
    HasSum (fun m : ℕ => ((m+h).choose h:ℂ) * q^m * z^(2*m+1)) (z/(1-q*z^2)^(h+1)) := by sorry

theorem budget (i r v e h g p : ℕ) (hr : r ≤ i)
    (hd : 3*v+h ≤ 2*e) (he : e = r+v) (hg : g ≤ e)
    (hp : p ≤ e-g + 2*(i-r)+1) :
    p+h+g ≤ 3*i+1 ∧
    (3*i+1 ≤ p → r = i ∧ v = 2*i ∧ h = 0 ∧ g = 0) ∧
    (1 ≤ h+g → 3*i ≤ p → r = i ∧ v+h = 2*i ∧ h+g = 1) := by sorry

theorem portPairs (a b c : ℕ) (ha : a+b = 2) (hb : b+c = 2) (hc : c+a = 2) :
    a = 1 ∧ b = 1 ∧ c = 1 := by sorry

theorem factors (D d q : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hD : 0 < D) (hd : 2 < d) (hq : 0 < q) :
    (D*d*q*(d-2))^(2*i)/(D*d*q)^(3*i) = scale D d q ^ i ∧
    (D*d*q*(d-2))^(2*i-1)*(d-2)/(D*d*q)^(3*i-1) = scale D d q ^ i ∧
    (D*d*q*(d-2))^(2*i-2)*(q*(d-2))/(D*d*q)^(3*i-2) = scale D d q ^ i * q/(d-2) := by sorry

theorem marked (i : ℕ) (N C : ℝ) (hi : 1 ≤ i) :
    (2*(N*(6*(i:ℝ)-3)/(12*i)) * ((6*(i:ℝ)-2)/(6*i-3))) =
      (3*(i:ℝ)-1)/(3*i)*N ∧
    (2 ≤ i → ((3*(i:ℝ)-1)/(3*i)) * (1/2) * (6*i/(6*i-6)) * 4 * (3*i-3) * C =
      2*(3*(i:ℝ)-1)*C) := by sorry

theorem cancellation (q x : ℂ) (hq : q ≠ 0) (hx : x ≠ 0) (hne : q ≠ x^2) :
    oddFactor q x + oddFactor q (q/x) = 0 := by sorry

theorem firstLap (q : ℂ) (m h : ℕ) (I : Finset ℕ) (x : ℕ → ℂ)
    (hq : q ≠ 0) (h₁ : q ≠ 1) (hx : ∀ i ∈ I, x i ≠ 0 ∧ q ≠ (x i)^2) :
    (∑ i ∈ I, (oddFactor q (x i) + oddFactor q (q/x i))) +
        m * oddFactor q 1 + (m+h:ℕ) * oddFactor q (-1) = -(h:ℂ)*q/(q-1) := by sorry

theorem oddSum (q B : ℝ) (t : ℕ → ℝ) (N : ℕ) (hq : 1 < q) (hB : 0 ≤ B)
    (ht : ∀ k : ℕ, 0 ≤ t k ∧ t k ≤ B*q^k) :
    Summable (oddTail q t) ∧
    (∑' j, oddTail q t (j+N)) ≤ B*(q/(q-1))^2*(1/q)^N := by sorry

theorem boundary (A q h b C T : ℝ) (i : ℕ) (H : ℝ)
    (hmark : H = 2*(3*(i:ℝ)-1)*C) :
    A^i*H*(-h*q/(q-1)+T) + A^i*H*b*h*q/(q-1) =
      A^i*(2*(3*(i:ℝ)-1)*C)*((b-1)*h*q/(q-1)+T) := by sorry

theorem obstruction (s : ℝ) (f : ℕ → ℂ) (B S : ℕ → Set ℝ) (u n : ℕ)
    (hs : 0 < s) (hu : u < n) (h₀ : (fresh B S u).Nonempty)
    (hg : ∀ j ≥ u, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ u, ∀ x ∈ fresh B S j, Across (S (j+1)) x)
    (hp : Poles s f (fresh B S n)) : ¬ Fits s f := by sorry

end HashimotoEdgeChallenge
