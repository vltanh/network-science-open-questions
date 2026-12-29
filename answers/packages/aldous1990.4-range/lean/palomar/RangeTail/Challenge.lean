module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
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
namespace RangeTail

variable {V : Type}

def Z (p : ℕ → ℝ) (t : ℕ) : ℝ := ∏ i ∈ range t, (1 - p i)

def H (p : ℕ → ℝ) (η : ℝ) (t : ℕ) : ℝ :=
  if η < Z p t then 1 / Z p (t+1) else 0

def weight (p : ℕ → ℝ) (a : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - a * p i)

/-- The discovery increment at index i refers to observation i+1. -/
def deviation (p B Y : ℕ → ℝ) (η : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, H p η i * (Y i - p i * B i)

def loss (p U B Y : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (U i - U (i+1) - Y i + p i * (B i - U i))

def test (p : V → ℕ → ℝ) (b : ℝ) (s : Finset ℕ) (v : V) : ℝ :=
  ∏ i ∈ s, (1 - p v i / b)

def score [Fintype V] (M w : V → ℝ) : ℝ := ∑ v, w v * M v

def mixed (a : ℝ) (f : ℕ → V → ℝ) (s : Finset ℕ) (v : V) : ℝ :=
  ∏ i ∈ s, (1 - a + a * f i v)

/-- Exponential lower envelope for the total product weight. -/
def profile (N m : ℕ) (a b : ℝ) : ℝ :=
  N * Real.exp (-(a / (1 - a * b)) * m / N)

end RangeTail
-- END SHARED DEFINITIONS

-- BEGIN WALK DEFINITIONS
namespace RangeTail

variable {V Ω : Type}

/-- Probability of a finite event under a mass function. -/
def prob [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω ∈ univ.filter E, μ ω

/-- A probability mass function on a finite space. -/
structure Law [Fintype Ω] (μ : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω = 1

/-- A function of the observations at indices strictly less than t. -/
def Known {B : Type} (X : ℕ → Ω → V) (t : ℕ) (f : Ω → B) : Prop :=
  ∀ ω ω', (∀ i < t, X i ω = X i ω') → f ω = f ω'

/-- Unit mass at the current state. -/
def hit (x v : V) : ℕ := if x = v then 1 else 0

/-- The first observation and each deterministic restart have distribution π.
At every other step the transition probabilities are given by P. -/
def trans (π : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop) (t : ℕ) (x v : V) : ℝ :=
  if t = 0 ∨ R t then π v else P x v

/-- A stationary reversible Markov chain up to a finite horizon. The step identity
is the usual conditional transition law tested against all functions of the past. -/
structure Walk [Fintype V] [Fintype Ω] (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ)
    (π : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop) : Prop extends Law μ where
  stationaryLaw : Law π
  rowLaw : ∀ x, Law (P x)
  balance : ∀ x y, π x * P x y = π y * P y x
  step : ∀ t < m, ∀ f : Ω → ℝ, Known X t f → ∀ v,
    ∑ ω, μ ω * f ω * (hit (X t ω) v : ℝ) =
      ∑ ω, μ ω * f ω * trans π P R t (X (t-1) ω) v

/-- Local time in the first m observations, including time zero. -/
def visits (X : ℕ → Ω → V) (m : ℕ) (ω : Ω) (v : V) : ℕ :=
  ∑ i ∈ range m, hit (X i ω) v

/-- The number of distinct states observed. -/
def discovered (X : ℕ → Ω → V) (m : ℕ) (ω : Ω) : ℕ :=
  ((range m).image fun i => X i ω).card

/-- Probability that a Poisson variable with parameter s is strictly below k. -/
def cdf (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range k, Real.exp (-s) * s ^ j / (j.factorial : ℝ)

/-- Mean shortage relative to a cap k for a Poisson variable. -/
def shortage (k : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range k, cdf (j+1) s

/-- Mean capped Poisson count. -/
def poissonCap (k : ℕ) (s : ℝ) : ℝ := k - shortage k s

/-- Excess of a capped count over the tangent at a to the mean capped Poisson count. -/
def gap (k : ℕ) (a : ℝ) (x : ℕ) : ℝ :=
  (min k x : ℕ) - (poissonCap k a + cdf k a * ((x : ℝ) - a))

/-- Weighted sum of excesses for vertex dependent caps and tangency points. -/
def excess [Fintype V] (X : ℕ → Ω → V) (m : ℕ) (k : V → ℕ)
    (a w : V → ℝ) (ω : Ω) : ℝ := ∑ v, w v * gap (k v) (a v) (visits X m ω v)

/-- Relative entropy on a finite space, used when ν is absolutely continuous with respect to μ. -/
def entropy [Fintype Ω] (ν μ : Ω → ℝ) : ℝ := ∑ ω, ν ω * Real.log (ν ω / μ ω)

/-- Excess in mean capped count over the Poisson law at the same mean. -/
def capDiff [Fintype Ω] (ν : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (k : ℕ) (v : V) : ℝ :=
  (∑ ω, ν ω * (min k (visits X m ω v) : ℕ)) -
    poissonCap k (∑ ω, ν ω * (visits X m ω v : ℝ))

end RangeTail
-- END WALK DEFINITIONS

-- BEGIN WORD DEFINITIONS
namespace RangeTail

variable {V : Type}

/-- The coordinate process on finite words. Only indices below T are used. -/
def coord (V : Type) [Nonempty V] (T : ℕ) (i : ℕ) (ω : Fin T → V) : V :=
  if hi : i < T then ω ⟨i,hi⟩ else Classical.arbitrary V

/-- Word probability under initial distribution ν and transition kernel P, with deterministic
restarts to ν at all indices in R. -/
def wordMass [Nonempty V] (ν : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop)
    (T : ℕ) (ω : Fin T → V) : ℝ :=
  ∏ i ∈ range T, trans ν P R i (coord V T (i-1) ω) (coord V T i ω)

/-- Simple random walk, with holding at isolated vertices. -/
def simpleWalk [Fintype V] (E : V → V → Prop) (x y : V) : ℝ :=
  if (univ.filter (E x)).card = 0 then (hit x y : ℝ)
  else if E x y then 1 / ((univ.filter (E x)).card : ℝ) else 0

end RangeTail
-- END WORD DEFINITIONS

open Real (exp log)

-- BEGIN ESTIMATE DEFINITIONS
namespace RangeTail

section
variable {Ω : Type} [Fintype Ω]

/-- Delayed differences need a nonpositive conditional mean only against tests
depending on increments strictly before the delay window. -/
def Delayed (μ : Ω → ℝ) (D : ℕ → Ω → ℝ) (m d : ℕ) : Prop :=
  ∀ i < m, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
    (∀ ω ω', (∀ j < i+1-d, D j ω = D j ω') → w ω = w ω') →
      ∑ ω, μ ω * w ω * D i ω ≤ 0

/-- Exponential rate at lag u before accounting for the net of budgets. -/
def rate (A ρ : ℝ) (u : ℕ) := ρ^2 / (32 * exp 2 * A * u)

end

section
variable {V Ω : Type} (X : ℕ → Ω → V)

/-- A mark on the last K visits to each state, determined by the suffix from i. -/
def mark (m K i : ℕ) (ω : Ω) : ℕ :=
  if visits X m ω (X i ω) - visits X i ω (X i ω) ≤ K then 1 else 0

/-- A charged match of an observation with a marked return after lag twice u. -/
def charge (m K u i : ℕ) (ω : Ω) : ℕ :=
  if 2*u ≤ i then mark X m K i ω * hit (X i ω) (X (i-2*u) ω) else 0

end

section
variable {V Ω : Type}

/-- Agreement on an interval of observation indices. -/
def Agree (X : ℕ → Ω → V) (l r : ℕ) (ω η : Ω) : Prop :=
  ∀ j, l ≤ j → j < r → X j ω = X j η

/-- A function of the observations from i through the final index m-1. -/
def Future (X : ℕ → Ω → V) (m i : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ ω η, Agree X i m ω η → f ω = f η

/-- A stretch of ordinary steps from i through j, with the starting state unrestricted. -/
def Clear (R : ℕ → Prop) (i j : ℕ) : Prop := ∀ r, i < r → r ≤ j → ¬ R r

variable [Fintype V]

/-- The transition probabilities across u ordinary steps. -/
def kernel (P : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => hit x y
  | u+1, x, y => ∑ z, kernel P u x z * P z y

end

section

/-- Data for a clipped prediction at lag u. -/
structure Forecast (V Ω : Type) where
  X : ℕ → Ω → V
  π : V → ℝ
  P : V → V → ℝ
  R : ℕ → Prop
  u : ℕ
  β : ℝ

namespace Forecast

variable {V Ω : Type} [Fintype V] (s : Forecast V Ω)

/-- A restart inside the double lag window calls for the stationary prediction. -/
def raw (i : ℕ) (ω : Ω) (v : V) : ℝ :=
  if 2*s.u ≤ i ∧ Clear s.R (i-2*s.u) i
  then kernel s.P s.u (s.X (i-s.u) ω) v else s.π v

end Forecast

end

section

/-- Unsatisfied cap after processing the first i retained observations. -/
def residual (k : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ := k - ∑ t ∈ range i, y t

/-- Unspent part of a fixed prediction budget. -/
def unspent (b : ℝ) (p : ℕ → ℝ) (i : ℕ) : ℝ := max 0 (b - ∑ t ∈ range i, p t)

/-- The coefficient only uses retained observations at indices below i-d. -/
def factor (d k : ℕ) (b : ℝ) (p : ℕ → ℝ) (y : ℕ → ℕ) (i : ℕ) : ℝ :=
  cdf (residual k y (i-d)) (unspent b p (i+1))

end

section
variable {V D : Type} [Fintype V] [Fintype D]

/-- Histogram length counts retained rows with multiplicity. -/
def length {m : ℕ} (f : D → Fin (m+1)) : ℕ := ∑ z, (f z).val

/-- A budget determined by a deterministic dictionary and a histogram. -/
def budget {m : ℕ} (T : D → V → ℝ) (q : ℝ) (f : D → Fin (m+1)) (v : V) : ℝ :=
  (∑ z, ((f z).val : ℝ) * T z v) / q

/-- The deterministic list of short histograms. -/
def cover (D : Type) [Fintype D] (m : ℕ) (q : ℝ) : Finset (D → Fin (m+1)) :=
  univ.filter fun f => (length f : ℝ) ≤ (2 : ℕ) * q * m

end

section

/-- Parameters of a single lag, with the logarithmic cost of enumerating its budgets. -/
structure Scale (A ρ : ℝ) (K u : ℕ) (δ q : ℝ) : Prop where
  pos : 0 < u
  delta : 0 < δ
  accuracy : 2 * δ * A ≤ ρ^2
  qpos : 0 < q
  qle : q ≤ 1
  clip : q * δ ≤ 1
  cost : q * δ * (A + (2*u : ℕ) * (K : ℝ)) ≤ ρ
  count : ∀ (D : Type) [Fintype D] (m : ℕ) (n : ℝ), 0 ≤ n →
    (Fintype.card D : ℝ) ≤ 3*n → (m : ℝ) ≤ A*n →
    ((cover D m q).card : ℝ) ≤ exp (rate A ρ u * n / 2)

end

end RangeTail
-- END ESTIMATE DEFINITIONS

open RangeTail
open scoped Classical

namespace RangeTailChallenge

theorem concentration {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (m : ℕ) (d x : ℝ) (hm : 0 < m) (hd : 0 < d) (hx : 0 ≤ x)
    (hn : ∀ ω, 0 ≤ μ ω) (ht : ∑ ω, μ ω = 1) (hb : ∀ i < m, ∀ ω, |X i ω| ≤ d)
    (hc : ∀ i < m, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
      (∀ u v, (∀ j < i, X j u = X j v) → w u = w v) →
      ∑ ω, μ ω * w ω * X i ω ≤ 0) :
    (∑ ω ∈ univ.filter (fun ω => x ≤ ∑ i ∈ range m, X i ω), μ ω) ≤
      Real.exp (-(x ^ 2) / (2 * m * d ^ 2)) := by sorry

theorem mass_charge (ρ b a d x y z : ℝ) (hr : 0 < ρ) (hb : 0 < b)
    (ha : ρ ≤ a) (hd : 0 ≤ d) (hu : d * ρ ≤ 1) (hx : b < x)
    (hy : 0 ≤ y) (hxy : x * y ≤ (ρ * b / 2)^2) :
    z ≤ 3 * |z - a * x| + 2 * |z - d * y| := by sorry

theorem choose_scale {I V : Type} [Fintype I] [Fintype V] (D : I → V → ℝ)
    (w : I → ℝ) (B r : ℝ) (hd : ∀ i v, 0 ≤ D i v)
    (hB : ∀ v, ∑ i, D i v ≤ B) (hw : ∀ i, 0 < w i)
    (hr : (Fintype.card V : ℝ) * B < r * ∑ i, w i) :
    ∃ i, ((univ.filter fun v => w i < D i v).card : ℝ) ≤ r := by sorry

theorem weight_power (p : ℕ → ℝ) (m : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1) :
    0 < weight p a m ∧ weight p a m ≤ (Z p m) ^ a := by sorry

theorem survival (p U B Y : ℕ → ℝ) (m : ℕ) (a η : ℝ)
    (ha : 1 ≤ a) (he : 0 < η) (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1)
    (h0 : U 0 = 1) (hU : ∀ i ≤ m, 0 ≤ U i ∧ U i ≤ 1)
    (hB : ∀ i < m, U i ≤ B i) (hY : ∀ i < m, Y i ≤ U i - U (i+1)) :
    weight p a m ≤ U m + η ^ (a - 1) + loss p U B Y m +
      weight p a m * deviation p B Y η m := by sorry

theorem profile_le {V : Type} [Fintype V] (p : V → ℕ → ℝ) (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a * b < 1)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1) :
    profile (Fintype.card V) m a b ≤ ∑ v, weight (p v) a m := by sorry

theorem thinning {V : Type} [Fintype V] (f : ℕ → V → ℝ) (M : V → ℝ)
    (s : Finset ℕ) (q c : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ u ⊆ s, score M (mixed q f s) - c * q * s.card ≤
      score M (fun v => ∏ i ∈ u, f i v) - c * u.card := by sorry

theorem sparse_test {V : Type} [Fintype V] (p : V → ℕ → ℝ) (M : V → ℝ)
    (m : ℕ) (a b c r K : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) → score M w ≤ K)
    (h : r + c * (a * b) * m < score M (fun v => weight (p v) a m)) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧ r < score M (test p b u) := by sorry

theorem certificate {V : Type} [Fintype V] (p U B Y : V → ℕ → ℝ) (m : ℕ)
    (a b η c r K : ℝ) (ha : 1 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (he : 0 < η) (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1)
    (h0 : ∀ v, U v 0 = 1) (hU : ∀ v, ∀ i ≤ m, 0 ≤ U v i ∧ U v i ≤ 1)
    (hB : ∀ v, ∀ i < m, U v i ≤ B v i)
    (hY : ∀ v, ∀ i < m, Y v i ≤ U v i - U v (i+1))
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      score (fun v => deviation (p v) (B v) (Y v) η m) w ≤ K)
    (h : (∑ v, U v m) + Fintype.card V * η ^ (a - 1) +
      (∑ v, loss (p v) (U v) (B v) (Y v) m) + r + c * (a * b) * m <
      profile (Fintype.card V) m a b) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧
      r < score (fun v => deviation (p v) (B v) (Y v) η m) (test p b u) := by sorry

theorem poissonTangent (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (k : V → ℕ) (a w : V → ℝ), (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      prob μ (fun ω => ε * Fintype.card V < excess X m k a w ω) ≤
        Real.exp (-c * Fintype.card V) := by sorry

theorem poissonComparison (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ ν : Ω → ℝ, Law ν → (∀ ω, 0 < ν ω → 0 < μ ω) →
      entropy ν μ ≤ c * Fintype.card V → ∀ k : V → ℕ,
      (∑ v, max 0 (capDiff ν X m (k v) v)) ≤ ε * Fintype.card V := by sorry

theorem rewardUpper (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (J : Type) [Fintype J] (k : V → J → ℕ) (w : V → J → ℝ),
      (∀ v j, 0 ≤ w v j) → (∀ v, ∑ j, w v j ≤ 1) →
      prob μ (fun ω => ∀ a : V → ℝ, (∀ v, 0 ≤ a v) → ∑ v, a v = m →
        (∑ v, ∑ j, w v j * poissonCap (k v j) (a v)) + ε * Fintype.card V <
          ∑ v, ∑ j, w v j * (min (k v j) (visits X m ω v) : ℕ)) ≤
        Real.exp (-c * Fintype.card V) := by sorry

theorem commonCap (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      prob μ (fun ω => ∃ i ≤ m, ∃ k : ℕ,
        Fintype.card V * poissonCap k ((i : ℝ) / Fintype.card V) + ε * Fintype.card V <
          ∑ v, (min k (visits X i ω v) : ℕ)) ≤ Real.exp (-c * Fintype.card V) := by sorry

theorem aldous (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        Real.exp (-c * Fintype.card V) := by sorry

theorem aldousStart (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V → ∀ x : V, Real.exp (-c * Fintype.card V) ≤ π x →
      prob μ (fun ω => X 0 ω = x ∧ ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        π x * Real.exp (-c * Fintype.card V) := by sorry

theorem aldousSymmetric (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (P : V → V → ℝ),
      Walk μ X T (fun _ => 1 / Fintype.card V) P (fun _ => False) →
      n₀ ≤ Fintype.card V → ∀ x : V,
      prob μ (fun ω => X 0 ω = x ∧ ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        (1 / Fintype.card V : ℝ) * Real.exp (-c * Fintype.card V) := by sorry

theorem wordWalk (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (π : V → ℝ)
    (P : V → V → ℝ) (R : ℕ → Prop) (hπ : Law π) (hp : ∀ x, Law (P x))
    (hb : ∀ x y, π x * P x y = π y * P y x) :
    Walk (wordMass π P R T) (coord V T) T π P R := by sorry

theorem dominatedRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν π : V → ℝ) (P : V → V → ℝ),
      Law ν → Law π → (∀ x, Law (P x)) → (∀ x y, π x * P x y = π y * P y x) →
      n₀ ≤ Fintype.card V → (∀ x, ν x ≤ Real.exp (c * Fintype.card V) * π x) →
      prob (wordMass ν P (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by sorry

theorem symmetricRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν : V → ℝ) (P : V → V → ℝ),
      Law ν → (∀ x, Law (P x)) → (∀ x y, P x y = P y x) → n₀ ≤ Fintype.card V →
      prob (wordMass ν P (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by sorry

theorem graphRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν : V → ℝ) (E : V → V → Prop),
      Law ν → (∀ x, ¬ E x x) → (∀ x y, E x y → E y x) → n₀ ≤ Fintype.card V →
      prob (wordMass ν (simpleWalk E) (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by sorry

theorem iidLowerTail (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass (fun _ : V => 1 / Fintype.card V)
      (fun _ _ => 1 / Fintype.card V) (fun _ => False) T) (fun ω =>
      (discovered (coord V T) T ω : ℝ) ≤
        Fintype.card V * (1 - Real.exp (-(T : ℝ) / Fintype.card V)) - x) ≤
      Real.exp (-(x^2) / (2*T)) := by sorry

theorem rareStart (n : ℕ) (hn : 1 < n) (δ : ℝ) (hδ : 0 < δ) [NeZero n] :
    ∃ (ν π : Fin n → ℝ) (P : Fin n → Fin n → ℝ),
      Law ν ∧ Law π ∧ (∀ x, 0 < π x) ∧ (∀ x, Law (P x)) ∧
      (∀ x y, π x * P x y = π y * P y x) ∧
      1 - δ ≤ prob (wordMass ν P (fun _ => False) n) (fun ω =>
        (1 + 1/4) * n * (1 - Real.exp (-1)) <
          (discovered (coord (Fin n) n) n ω : ℝ)) := by sorry

theorem iidRewardLower (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
    (m : ℕ) (hm : 0 < m) (π : V → ℝ) (hπ : Law π)
    (k : V → J → ℕ) (w : V → J → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (ht : ∀ v, ∑ j, w v j ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass π (fun _ => π) (fun _ => False) m) (fun ω =>
      (∑ v, ∑ j, w v j * (min (k v j) (visits (coord V m) m ω v) : ℕ)) ≤
        (∑ v, ∑ j, w v j * poissonCap (k v j) (m * π v)) - x) ≤
      Real.exp (-(x^2)/(2*m)) := by sorry

theorem capDecomposition (f : ℕ → ℝ) (m : ℕ) (h0 : f 0 = 0) (h1 : f 1 ≤ 1)
    (hinc : ∀ i, f i ≤ f (i+1))
    (hdec : ∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) :
    ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ≤ 1) ∧
      ∀ x : ℕ, f (min m x) = ∑ j, w j * (min (j.val+1) x : ℕ) := by sorry

theorem relativeCaps (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, ∃ k : ℕ,
        (1 + ε) * Fintype.card V * poissonCap k ((m : ℝ) / Fintype.card V) <
          ∑ v, (min k (visits X m ω v) : ℕ)) ≤ Real.exp (-c * Fintype.card V) := by sorry

theorem concaveRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, ∃ f : ℕ → ℝ, f 0 = 0 ∧
        (∀ i, f i ≤ f (i+1)) ∧ (∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) ∧
        (1 + ε) * Fintype.card V * (∑ j ∈ range m,
          (f (j+1) - f j) * (1 - cdf (j+1) ((m : ℝ) / Fintype.card V))) <
          ∑ v, f (visits X m ω v)) ≤ Real.exp (-c * Fintype.card V) := by sorry

theorem delayed_tail {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}
    {D : ℕ → Ω → ℝ} {u m : ℕ} {ρ A n : ℝ}
    (hμ : Law μ) (hu : 0 < u) (hA : 1 ≤ A) (hm : (m : ℝ) ≤ A * n)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hb : ∀ i < m, ∀ ω, |D i ω| ≤ 2) (hc : Delayed μ D m (2*u)) :
    prob μ (fun ω => ρ * n < ∑ i ∈ range m, D i ω) ≤ exp (-rate A ρ u * n) := by sorry

theorem charge_sum {V Ω : Type} (X : ℕ → Ω → V)
    (m K : ℕ) (S : Finset ℕ) (ω : Ω) :
    ∑ u ∈ S, ∑ i ∈ range m, charge X m K u i ω ≤ m * K := by sorry

theorem reverse_identity {V Ω : Type} [Fintype V] (s : Forecast V Ω)
    [Fintype Ω] {μ : Ω → ℝ} {m : ℕ}
    (h : Walk μ s.X m s.π s.P s.R) {i : ℕ} (hi : i < m)
    (hl : 2*s.u ≤ i) (f : Ω → ℝ) (hf : Future s.X m i f) :
    ∑ ω, μ ω * f ω * (hit (s.X i ω) (s.X (i-2*s.u) ω) : ℝ) =
      ∑ ω, μ ω * f ω * s.raw i ω (s.X i ω) := by sorry

theorem potential (m d k x : ℕ) (p : ℕ → ℝ) (y : ℕ → ℕ) {a b β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hp : ∀ i < m, 0 ≤ p i ∧ p i ≤ β)
    (hy : ∀ i < m, y i ≤ 1) (hx : ∑ i ∈ range m, y i ≤ x) :
    gap k a x ≤ ((residual k y m : ℝ) - ↑(k-x)) +
      2 * |(∑ i ∈ range m, p i) - b| + β * ∑ i ∈ range m, p i + β * (d * k) +
      ∑ i ∈ range m, (factor d k b p y i - cdf k a) * ((y i : ℝ) - p i) := by sorry

theorem budget_cover {V D : Type} [Fintype V] [Fintype D]
    (T : D → V → ℝ) (g : ℕ → D) (m : ℕ) {q δ ρ A : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hδA : 2 * δ * A ≤ ρ^2) (hm : (m : ℝ) ≤ A * Fintype.card V)
    (hp : ∀ i < m, ∀ v, 0 ≤ T (g i) v ∧ T (g i) v ≤ q * δ)
    (hs : ∀ i < m, ∑ v, T (g i) v ≤ 1) :
    ∃ f : D → Fin (m+1), (length f : ℝ) ≤ 2 * q * m ∧
      ∑ v, |(∑ i ∈ range m, T (g i) v) - budget T q f v| ≤ ρ * Fintype.card V := by sorry

theorem cover_bound (D : Type) [Fintype D] (m : ℕ) (q : ℝ) {x : ℝ} (hx : 0 < x) :
    ((cover D m q).card : ℝ) ≤
      exp (Fintype.card D * log (1+x) + 2*q*m * log (1+1/x)) := by sorry

theorem scales {A ρ : ℝ} (hA : 1 ≤ A) (hρ : 0 < ρ) (K : ℕ) :
    ∃ (δ : ℝ) (q : ℕ → ℝ) (U : ℕ), 0 < U ∧
      K * A + 1 < ρ * ∑ u ∈ Icc 1 U, q u * δ ∧
      ∀ u > 0, Scale A ρ K u δ (q u) := by sorry

theorem gap_large {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k > K, ∀ (x : ℕ) (a : ℝ), 0 ≤ a → gap k a x ≤ δ * x := by sorry

theorem targetCover {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {m : ℕ} {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X m π P (fun _ => False))
    (hm : 2 ≤ m) (B : Finset V) (hb : B.card ≤ m) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob μ (fun ω => B ⊆ (range m).image (fun i => X i ω)) * x^(m - B.card) ≤
      ((1+x)/2)^(m-2) := by sorry

theorem fastestCover {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 2 ≤ Fintype.card V) :
    prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) ≤
      (1/2:ℝ)^(Fintype.card V-2) := by sorry

theorem graphCover {V : Type} [Fintype V] [Nonempty V] (m : ℕ) (hm : 2 ≤ m)
    (hn : Fintype.card V ≤ m) (ν : V → ℝ) (hν : Law ν) (E : V → V → Prop)
    (he : ∀ v w, E v w → E w v) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob (wordMass ν (simpleWalk E) (fun _ => False) m) (fun ω =>
      discovered (coord V m) m ω = Fintype.card V) * x^(m - Fintype.card V) ≤
      (Fintype.card V : ℝ)^2 * ((1+x)/2)^(m-2) := by sorry

theorem cycleCover (n : ℕ) (hn : 3 ≤ n) [NeZero n] :
    let E : ZMod n → ZMod n → Prop := fun v w => w = v + 1 ∨ w = v - 1
    let π : ZMod n → ℝ := fun _ => 1 / (n:ℝ)
    Law π ∧ (∀ v, Law (simpleWalk E v)) ∧ (∀ v w, simpleWalk E v w = simpleWalk E w v) ∧
      prob (wordMass π (simpleWalk E) (fun _ => False) n)
        (fun ω => discovered (coord (ZMod n) n) n ω = n) = (1/2:ℝ)^(n-2) := by sorry

theorem coverStability {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 3 ≤ Fintype.card V) :
    (prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V))^2 ≤
      ((1/2:ℝ)^(Fintype.card V-2))^2 *
        ∑ ω, μ ω * (if X 0 ω = X 1 ω then 0 else
          4 * P (X 1 ω) (X 0 ω) * (1 - P (X 1 ω) (X 0 ω))) := by sorry

theorem coverRigidity {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 3 ≤ Fintype.card V)
    (he : prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) =
      (1/2:ℝ)^(Fintype.card V-2)) :
    (∀ v, 0 < π v) ∧ (∀ v w, 0 < P v w → v ≠ w ∧ P v w = 1/2) ∧
    (∀ v w, π v = π w) ∧ ∀ v w, Relation.ReflTransGen (fun v w => 0 < P v w) v w := by sorry

end RangeTailChallenge
