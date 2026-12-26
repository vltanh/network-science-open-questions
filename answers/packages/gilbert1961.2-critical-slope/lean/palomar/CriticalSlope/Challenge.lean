module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory

namespace CriticalSlope

variable {I A : Type*} [DecidableEq I]

/-- Replace the coordinates in a set by a second sample. -/
def mix (s : Finset I) (x y : I → A) : I → A := fun i => if i ∈ s then y i else x i

def Agrees (s : Finset I) (x y : I → A) : Prop := ∀ i ∈ s, y i = x i

def Drops (E : Set (I → A)) (i : I) : Set ((I → A) × (I → A)) :=
  {p | p.1 ∈ E ∧ mix {i} p.1 p.2 ∉ E}

variable [MeasurableSpace A]

/-- The observed sets after each step of a deterministic decision algorithm.
An idle step leaves the observed set unchanged. -/
structure Plan (E : Set (I → A)) (T : ℕ) where
  seen : ℕ → (I → A) → Finset I
  event : MeasurableSet E
  fibers : ∀ t ≤ T, ∀ s, MeasurableSet {x | seen t x = s}
  empty : ∀ x, seen 0 x = ∅
  one : ∀ t < T, ∀ x, seen (t+1) x = seen t x ∨
    ∃ i ∉ seen t x, seen (t+1) x = insert i (seen t x)
  causal : ∀ t ≤ T, ∀ x y, Agrees (seen t x) x y → seen t y = seen t x
  next : ∀ t < T, ∀ x y, Agrees (seen t x) x y → seen (t+1) y = seen (t+1) x
  decides : ∀ x y, Agrees (seen T x) x y → (y ∈ E ↔ x ∈ E)

variable {E : Set (I → A)} {T : ℕ}

def Plan.queried (P : Plan E T) (i : I) : Set (I → A) := {x | i ∈ P.seen T x}

end CriticalSlope

namespace CriticalSlope


/-- The conditional event probability averaged over a Poisson count. -/
noncomputable def law (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑' k, t^k / k.factorial * p k

def diff (p : ℕ → ℝ) (k : ℕ) := p (k+1) - p k


/-- Geometric input at one rate t. u is a common upper scale for long
occupied arms. The conditional probabilities refer to counts in one cell
and in the entire domain. -/
structure Observation (I A : Type*) [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (n T : ℕ) (t a K u v : ℝ) (whole : ℕ → ℝ) where
  ν : I → Measure A
  prob : ∀ i, IsProbabilityMeasure (ν i)
  E : Set (I → A)
  Q : Fin n → Plan E T
  shift : I → Fin 4 → Equiv.Perm (Fin n)
  p : I → ℕ → ℝ
  bounded : ∀ i k, p i k ∈ Set.Icc (0:ℝ) 1
  increasing : ∀ i, Monotone (p i)
  unconditional : ∀ i, (Measure.pi ν).real E = law (p i) t
  remove : ∀ i, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops E i) ≤
    (Measure.pi ν).real E - p i 0
  add : ∑ i, law (diff (p i)) t =
    Fintype.card I * law (diff whole) (Fintype.card I * t)
  variance : v ≤ (Measure.pi ν).real E * (1 - (Measure.pi ν).real E)
  arms : ∀ i j, ∃ d, ∃ s B r w : ℝ, s = ((shift i d j).val:ℝ)+1 ∧
    0 ≤ B ∧ 0 ≤ r ∧ 0 ≤ w ∧ s ≤ n * (K * B)^2 ∧ r * B ≤ K * u ∧
    w ≤ K * s^(-a) ∧ (Measure.pi ν).real ((Q j).queried i) ≤ r * w


section

variable {R X A : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] {J : Type*} [Fintype J] [Nonempty J] {T : ℕ}
    (ν : R × X → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {F : Set (R × X → A)} {D w : R → ℝ}

/-- A local circuit test covers the effect of a forced disc. Its cost
compares mark classes at a common price b. -/
def Covered (ν : R × X → Measure A) (F : Set (R × X → A)) (J : Type*) [Fintype J]
    (T : ℕ) (w : R → ℝ) (d c : ℝ) : Prop :=
  ∃ (b : ℝ) (G : Set (R × X → A)) (H : J → Set (R × X → A)) (Q : ∀ j, Plan (H j) T),
    0 < b ∧ (∀ j, H j ∩ G ⊆ H j ∩ F) ∧
    (∀ j, (Measure.pi ν).real (H j) * (Measure.pi ν).real G ≤
      (Measure.pi ν).real (H j ∩ G)) ∧
    (∀ j, b * d ≤ (Measure.pi ν).real (H j) * ((Measure.pi ν).real G -
      (Measure.pi ν).real F)) ∧
    (∀ r, ∑ j, ∑ x : X, (Measure.pi ν).real ((Q j).queried (r,x)) ≤
      Fintype.card J * (b*c) * w r)

end

/-- Marked Poisson cells. Each mark class has a common bound on resampling
at every location. The comparison tests can vary with the class. -/
structure Marked (R X A J : Type*) [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] [Fintype J] (T : ℕ) (t n m a K u v : ℝ) (whole : ℕ → ℝ) where
  ν : R × X → Measure A
  prob : ∀ i, IsProbabilityMeasure (ν i)
  F : Set (R × X → A)
  Q : J → Plan F T
  w : R → ℝ
  D : R → ℝ
  c : R → ℝ
  variance : v ≤ (Measure.pi ν).real F * (1 - (Measure.pi ν).real F)
  cost : ∀ r, ∑ j, ∑ x : X, (Measure.pi ν).real ((Q j).queried (r,x)) ≤
    Fintype.card J * (Fintype.card X * K * (u*n^(-a))) * w r
  pos : ∀ r, 0 ≤ D r
  drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1
  weight : ∀ r, 0 ≤ w r
  coeff : ∀ r, 0 ≤ c r
  tail : ∑ r, c r ≤ 1/2
  tests : ∀ r, w r ≤ K ∨ Covered ν F J T w (w r * D r) (c r)
  rate : Fintype.card X * (∑ r, D r) ≤ K * (m * law (diff whole) (m*t))

end CriticalSlope

open Filter Topology Real CriticalSlope

namespace CriticalSlopeChallenge

theorem arm_scale {s n K p q B : ℝ}
    (hs : 0 < s) (hn : 0 ≤ n) (hk : 0 ≤ K) (hp : 0 ≤ p) (hb : 0 ≤ B)
    (cover : s ≤ n * (K * B)^2) (glue : p * B ≤ K * q) :
    p ≤ K^2 * q * n^(1/2:ℝ) * s^(-1/2:ℝ) := by sorry

theorem covariance_bound {I A : Type*} [DecidableEq I] [MeasurableSpace A] {E : Set (I → A)}
    {T : ℕ} (P : Plan E T) [Fintype I] (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {F : Set (I → A)} (hF : MeasurableSet F) :
    (Measure.pi ν).real (E ∩ F) - (Measure.pi ν).real E * (Measure.pi ν).real F ≤
      ∑ i, (Measure.pi ν).real (P.queried i) *
        ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) := by sorry

theorem query_bound {I A : Type*} [DecidableEq I] [MeasurableSpace A] {E : Set (I → A)}
    {T : ℕ} (P : Plan E T) [Fintype I] (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    :
    (Measure.pi ν).real E * (1 - (Measure.pi ν).real E) ≤
      ∑ i, (Measure.pi ν).real (P.queried i) *
        ((Measure.pi ν).prod (Measure.pi ν)).real (Drops E i) := by sorry

theorem law_deriv {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (law p) (law (diff p) x) x := by sorry

theorem cell_bound {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (0:ℝ) 1) (mon : Monotone p)
    {t : ℝ} (ht : 0 < t) :
    law p t - p 0 ≤ t * Real.exp t * law (diff p) t := by sorry

theorem query_cost {s n K p q B v w a : ℝ}
    (hs : 0 < s) (hn : 0 ≤ n) (hk : 0 ≤ K) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (cover : s ≤ n * (K * B)^2)
    (glue : p * B ≤ K * q) (vacant : v ≤ K * s^(-a)) (query : w ≤ p * v) :
    w ≤ K^3 * q * n^(1/2:ℝ) * s^(-1/2-a) := by sorry

theorem power_sum {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) :
    (∑ k : Fin n, ((k.val:ℝ)+1) ^ (b-1)) ≤ (n:ℝ)^b / b := by sorry

theorem shift_bound {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ}
    {a R : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hr : 0 ≤ R)
    (shift : Fin 4 → Equiv.Perm (Fin n))
    (point : ∀ j, ∃ u, q j ≤ R * (n:ℝ)^(1/2:ℝ) *
      (((shift u j).val:ℝ)+1)^(-1/2-a)) :
    ∑ j, q j ≤ n * (4 * R / (1/2-a) * (n:ℝ)^(-a)) := by sorry

theorem circuit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H F G : Set Ω} (cover : H ∩ G ⊆ H ∩ F)
    (positive : μ.real H * μ.real G ≤ μ.real (H ∩ G)) :
    μ.real H * (μ.real G - μ.real F) ≤ μ.real (H ∩ F) - μ.real H * μ.real F := by sorry

theorem test_bound {R X A : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] {J : Type*} [Fintype J] [Nonempty J] {T : ℕ}
    (ν : R × X → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {F : Set (R × X → A)} {D w : R → ℝ}
    {L b : ℝ} (H : J → Set (R × X → A))
    (Q : ∀ j, Plan (H j) T) (hF : MeasurableSet F)
    (gain : ∀ j, b ≤ (Measure.pi ν).real (H j ∩ F) -
      (Measure.pi ν).real (H j) * (Measure.pi ν).real F)
    (pos : ∀ r, 0 ≤ D r)
    (drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1)
    (cost : ∀ r, ∑ j, ∑ x : X, (Measure.pi ν).real ((Q j).queried (r,x)) ≤
      Fintype.card J * L * w r) :
    b ≤ L * ∑ r, w r * D r := by sorry

theorem absorb {R X A : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] {J : Type*} [Fintype J] [Nonempty J] {T : ℕ}
    (ν : R × X → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    {F : Set (R × X → A)} {D w : R → ℝ}
    {c : R → ℝ} {B : ℝ} (hF : MeasurableSet F)
    (pos : ∀ r, 0 ≤ D r)
    (drop : ∀ i : R × X, ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) ≤ D i.1)
    (hw : ∀ r, 0 ≤ w r) (hb : 0 ≤ B) (hc : ∀ r, 0 ≤ c r) (tail : ∑ r, c r ≤ 1/2)
    (tests : ∀ r, w r ≤ B ∨ Covered ν F J T w (w r * D r) (c r)) :
    ∑ r, w r * D r ≤ 2*B * ∑ r, D r := by sorry

theorem window {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    {n T : ℕ} [NeZero n] {a K u v : ℝ} {whole : ℕ → ℝ}
    {l h : ℝ} (hl : 0 < l) (hh : l < h)
    (ha : 0 < a) (ha' : a < 1/2) (hk : 0 ≤ K) (hu : 0 ≤ u)
    (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (jump : law whole (Fintype.card I * h) - law whole (Fintype.card I * l) ≤ 1)
    (data : ∀ x ∈ Set.Ioo l h, Nonempty (Observation I A n T x a K u v whole)) :
    v * (h-l) ≤ (4*K^3/(1/2-a) * (h*exp h)) * (u * (n:ℝ)^(-a)) := by sorry

theorem eliminate {a n t y : ℝ} (ha : 0 < a) (hn : 0 < n) (ht : 0 < t)
    (cost : t ≤ y * n^(-a)) (scale : 1 ≤ y * √n) :
    t^(1 / (1+2*a)) ≤ y := by sorry

theorem strict_window {I A : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    {n T : ℕ} [NeZero n] {a K u v : ℝ} {whole : ℕ → ℝ}
    {l h M : ℝ} (hl : 0 < l) (hh : l < h)
    (ha : 0 < a) (ha' : a < 1/2) (hk : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 < v)
    (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (jump : law whole (Fintype.card I * h) - law whole (Fintype.card I * l) ≤ 1)
    (data : ∀ x ∈ Set.Ioo l h, Nonempty (Observation I A n T x a K u v whole))
    (uniform : 4*K^3/(1/2-a) * (h * exp h) ≤ v*M)
    (scale : 1 ≤ M * u * √(n:ℝ)) :
    (h-l)^(1/(1+2*a)) ≤ M*u := by sorry

theorem marked_response {R X A J : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] [Fintype J] [Nonempty J] {T : ℕ} {t n m a K u v : ℝ}
    {whole : ℕ → ℝ}
    (P : Marked R X A J T t n m a K u v whole)
    (hn : 0 < n) (hk : 0 ≤ K) (hu : 0 ≤ u) :
    v ≤ 2*K^3 * (u*n^(-a)) * (m * law (diff whole) (m*t)) := by sorry

theorem marked_power {R X A J : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    [MeasurableSpace A] [Fintype J] [Nonempty J] {T : ℕ} {n m a K u v : ℝ}
    {whole : ℕ → ℝ}
    {l h M : ℝ} (hh : l < h) (ha : 0 < a) (hn : 0 < n)
    (hk : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 < v)
    (hw : ∀ k, whole k ∈ Set.Icc (0:ℝ) 1)
    (jump : law whole (m*h) - law whole (m*l) ≤ 1)
    (data : ∀ x ∈ Set.Ioo l h, Nonempty (Marked R X A J T x n m a K u v whole))
    (uniform : 2*K^3 ≤ v*M) (scale : 1 ≤ M*u*√n) :
    (h-l)^(1/(1+2*a)) ≤ M*u := by sorry

theorem vertical {a C : ℝ} {θ : ℝ → ℝ} (ha : 0 < a) (hc : 0 < C)
    (bound : ∀ᶠ h in 𝓝[>] (0:ℝ), h^(1/(1+2*a)) ≤ C * θ h) :
    Tendsto (fun h => θ h / h) (𝓝[>] 0) atTop := by sorry

theorem entropy_power {b K A h u : ℝ} (hb : b < 2) (hk : 0 ≤ K) (ha : 0 ≤ A) (hh : 0 < h)
    (input : ∀ r : ℝ, 1 ≤ r → ∃ x p : ℝ, 0 ≤ x ∧ 0 ≤ p ∧ u ≤ x ∧ p ≤ K*r^(-b) ∧
      (x-p)^2 ≤ A*h^2*x*r^2*p^2) (small : h ≤ 1) :
    u ≤ (2*K+4*A*K^2)*h^(2*b/(2-b)) := by sorry

theorem deficit {u : ℝ} (hu : 0 ≤ u) :
    u^2/2-u^3/6 ≤ u - (1-exp (-u)) ∧ u - (1-exp (-u)) ≤ u^2/2 := by sorry

theorem shortcut_slope {σ d q C t : ℝ} {χ Q ρ : ℝ → ℝ} (hs : 0 < σ) (hd : 0 < d)
    (hq : 0 < q) (crit : σ * χ t = 1) (deriv : HasDerivAt χ d t)
    (mom : Tendsto Q (𝓝[>] 0) (𝓝 q)) (vanish : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (bounds : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < ρ h ∧
      σ^2 * Q h / 2 - C * ρ h ≤ (σ * χ (t+h) - 1) / ρ h ∧
      (σ * χ (t+h) - 1) / ρ h ≤ σ^2 * Q h / 2) :
    0 < 2*d/(σ*q) ∧ Tendsto (fun h => ρ h / h) (𝓝[>] 0) (𝓝 (2*d/(σ*q))) := by sorry

end CriticalSlopeChallenge
