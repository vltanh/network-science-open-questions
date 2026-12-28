module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Binomial sampling of cumulative advantage distributions

Ratios of consecutive cells determine a local beta parameter.
Binomial sampling forces it to vary. At a finite cutoff the
last ratios determine the original shape and sampling rate.
-/

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PriceSample

/-- Index zero means one success. The common multiplier is arbitrary. -/
def Profile (c : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 0 < x i ∧ (i + 1 + c) * x (i+1) = (i + 1) * x i

/-- Hold only the cells for one through M successes. -/
def cut (M : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < M then x i else 0

/-- Weight of i failures among s+i independently sampled items, omitting the common power of p. -/
def weight (q : ℝ) (s i : ℕ) : ℝ :=
  ((s+i).choose i : ℝ) * q^i

/-- The Taylor coefficient divided by the corresponding power of the retention rate. -/
def raw (d : ℕ) (p : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' i, weight (1-p) (j+d) i * x (j+i)

/-- The expected cell frequency with one publication protected when d = 0,
and with positive observed counts only when d = 1. -/
def sample (d : ℕ) (p : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  p^(j+d) * raw d p x j

/-- Second beta argument inferred by matching the ratio of successive cells. -/
def fit (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  (j+1 : ℝ) * (y j / y (j+1) - 1)

/-- Coefficients of the discrepancy from a proposed parameter b before Taylor expansion. -/
def errorTerm (d : ℕ) (p b : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℝ) * x k - (k + 1 + p*b + (1-p)*(k+2+d)) * x (k+1) +
    (1-p)*(k+2+d) * x (k+2)

/-- Rising product divided by the factorial. -/
def rise (a : ℝ) : ℕ → ℝ :=
  Nat.rec 1 (fun k v => (a+k)*v/(k+1))

/-- The k-th forward difference using the convention x(j) minus x(j+1). -/
def level (x : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  Nat.rec x (fun _ f j => f j - f (j+1))

/-- Multiplication of formal series in the deletion probability. -/
def product (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.antidiagonal n, f i.1 * g i.2

end PriceSample
-- END SHARED DEFINITIONS

open PriceSample
open scoped Classical

namespace PriceSampleChallenge

theorem residual (d : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : ℝ)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n, x n ∈ Icc 0 C) (j : ℕ) :
    HasSum (fun i => weight (1-p) (j+1+d) i * errorTerm d p b x (j+i))
      ((j+1 : ℝ)*raw d p x j - p*(j+1+b)*raw d p x (j+1)) := by sorry

theorem whole {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) (j : ℕ) :
    c < fit (sample d p x) j ∧ fit (sample d p x) (j+1) < fit (sample d p x) j ∧
      fit (sample d p x) j ≤ c + (1-p)*c*(c-d)/(p*(j+2+c)) := by sorry

theorem limitFit {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) :
    Tendsto (fit (sample d p x)) atTop (𝓝 c) := by sorry

theorem turn {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : (d : ℝ) ≤ c) (hc : 0 < c) (hx : Profile c x) {M j : ℕ} (hj : j+4 ≤ M)
    (h : fit (sample d p (cut M x)) j ≤ fit (sample d p (cut M x)) (j+1)) :
    fit (sample d p (cut M x)) (j+1) < fit (sample d p (cut M x)) (j+2) := by sorry

theorem terminal (d : ℕ) {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hc : 0 < c) (hx : Profile c x) (j : ℕ) :
    let y := sample d p (cut (j+3) x)
    let r : ℝ := j+2
    let a := r+d
    let S := y (j+1) / y (j+2)
    let h := (1-p)/p
    let F := (2*r+d)*S + a*(r*S-1)
    let Q := a*(r+1)*(a+1)
    0 < S ∧ fit y (j+1) = c + (c + r*(a+1))*h ∧
      S*(fit y (j+1) - fit y j) = F*h - Q*h^2/2 ∧ Q*h < F := by sorry

theorem identify (d : ℕ) {p c p' c' : ℝ} {x x' : ℕ → ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hc : 0 < c) (hx : Profile c x) (hp' : 0 < p') (hu' : p' ≤ 1)
    (hc' : 0 < c') (hx' : Profile c' x') (j : ℕ)
    (h : ∀ k ∈ ({j, j+1} : Set ℕ),
      fit (sample d p (cut (j+3) x)) k = fit (sample d p' (cut (j+3) x')) k) :
    p = p' ∧ c = c' := by sorry

theorem finiteGap (d : ℕ) {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hu : p < 1)
    (hc : 0 < c) (hx : Profile c x) (j : ℕ) :
    fit (sample d p (cut (j+3) x)) j < fit (sample d p (cut (j+3) x)) (j+1) := by sorry

theorem noShift {d : ℕ} {p c : ℝ} {x : ℕ → ℝ} (hp : 0 < p) (hu : p < 1)
    (hd : (d : ℝ) < c) (hx : Profile c x) :
    (¬ ∃ b, ∀ i, fit (sample d p x) i = b) ∧
    ∀ M : ℕ, 3 ≤ M → ¬ ∃ b, ∀ i, i+1 < M → fit (sample d p (cut M x)) i = b := by sorry

theorem levelProfile {c : ℝ} {x : ℕ → ℝ} (hc : 0 < c) (hx : Profile c x) (k : ℕ) :
    Profile (c+k) (level x k) := by sorry

theorem productIdentity (d : ℕ) {c : ℝ} {x : ℕ → ℝ} (hc : 0 < c)
    (hx : Profile c x) (j : ℕ) :
    product (fun i => weight 1 (j+d) i * x (j+i)) (rise (c-1)) =
    product (fun i => rise (c-d) i * level x i j) (rise (j+d)) := by sorry

theorem shifts {d : ℕ} {c p : ℝ} {x : ℕ → ℝ}
    (hc : 1 < c) (hd : (d : ℝ) < c) (hp : 0 < p) (hu : p < 1)
    (hx : Profile c x) (j : ℕ) :
    let N := ∑' i, rise (c-1) i * (1-p)^i
    0 < N ∧ (∀ i, 0 < rise (c-d) i * (1-p)^i) ∧
      HasSum (fun i => rise (c-d) i * (1-p)^i * level x i j)
        (sample d p x j * N) := by sorry

theorem finiteAbove {d : ℕ} {p c : ℝ} {x : ℕ → ℝ}
    (hp : 0 < p) (hu : p < 1) (hd : (d : ℝ) ≤ c) (hc : 0 < c)
    (hx : Profile c x) {M j : ℕ} (hj : j+2 ≤ M) :
    c < fit (sample d p (cut M x)) j := by sorry

theorem marked (n j : ℕ) (p : ℝ) :
    (j+1 : ℝ) * (((n+1).choose (j+1) : ℝ)*p^(j+1)*(1-p)^(n-j)) =
      p*(n+1)*((n.choose j : ℝ)*p^j*(1-p)^(n-j)) := by sorry

end PriceSampleChallenge
