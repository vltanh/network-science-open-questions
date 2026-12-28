module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# Conductance and spectral inclusion for finite chains

The jump generator is a positive multiple of I − P. The operator P
acts on functions, and the lower bound tests all binary functions.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

abbrev Kernel (X : Type) := (X → ℝ) → X → ℝ

variable {X : Type} [Fintype X]

def avg (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

/-- A nonnegative unital linear operator preserving a strictly positive law. -/
structure Stationary (P : Kernel X) (μ : X → ℝ) : Prop where
  pos : ∀ x, 0 < μ x
  norm : ∑ x, μ x = 1
  one : ∀ x, P (fun _ => 1) x = 1
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x
  add : ∀ f g x, P (fun y => f y + g y) x = P f x + P g x
  mul : ∀ (a : ℝ) f x, P (fun y => a * f y) x = a * P f x
  inv : ∀ f, avg μ (P f) = avg μ f

def Binary (g : X → ℝ) : Prop := ∀ x, g x = 0 ∨ g x = 1

def energy (P : Kernel X) (μ g f : X → ℝ) : ℝ :=
  ∑ x, μ x * (g x * (f x - P f x))

def spread (μ g : X → ℝ) : ℝ := avg μ g * (1 - avg μ g)

def lower (P : Kernel X) (μ : X → ℝ) (k : ℝ) : Prop :=
  ∀ g, Binary g → k * spread μ g ≤ energy P μ g g

/-- Lower bound and an attaining cut of strictly positive variance. -/
def exactCut (P : Kernel X) (μ : X → ℝ) (k : ℝ) : Prop :=
  lower P μ k ∧ ∃ g, Binary g ∧ 0 < spread μ g ∧ k * spread μ g = energy P μ g g

def spot (y x : X) : ℝ := if x = y then 1 else 0

/-- The normalized Green matrix for the generator I − P. -/
structure Green (P : Kernel X) (μ : X → ℝ) (G : X → X → ℝ) : Prop where
  rows : ∀ x, ∑ y, G x y = 0
  cols : ∀ x y, G x y - P (fun z => G z y) x = spot y x - μ y

def tr (G : X → X → ℝ) : ℝ := ∑ y, G y y

def exitSum (P : Kernel X) : ℝ := ∑ x, (1 - P (spot x) x)

/-- A constant image after d steps, equivalent to nilpotence modulo constants. -/
def forgets (P : Kernel X) (d : ℕ) : Prop :=
  ∀ f x y, (P^[d] f) x = (P^[d] f) y

abbrev Sites (d l : ℕ) := Fin d ⊕ Fin l

variable {d l : ℕ}

def sink (f : Sites d l → ℝ) : ℝ := (∑ j, f (.inr j)) / l

def read (f : Sites d l → ℝ) (i : ℕ) : ℝ :=
  if h : i < d then f (.inl ⟨i,h⟩) else sink f

/-- The clock stops in a block whose next value is uniformly sampled. -/
def tick (f : Sites d l → ℝ) : Sites d l → ℝ
  | .inl i => read f (i.val + 1)
  | .inr _ => sink f

def step (r : ℝ) (B : (Sites d l → ℝ) → ℝ) : Kernel (Sites d l) :=
  fun f x => B f + r * tick f x

def age (r : ℝ) : Kernel (Sites d 1) :=
  step r (fun f => (1-r) * read f 0)

def weights (r : ℝ) : Sites d 1 → ℝ
  | .inl i => (1-r) * r^i.val
  | .inr _ => r^d

def duration (d : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range d, r^i

def ratio (l : ℕ) : ℝ := (l : ℝ) / (l+1)

def clock : Kernel (Sites d l) :=
  step (ratio l) fun f =>
    (ratio l * read f 0 + (1 - ratio l) * ∑ i, f (.inl i)) / ((d : ℝ) + l)

def uniform (_ : Sites d l) : ℝ := 1 / ((d : ℝ) + l)

def initial : Sites d l → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Real and imaginary parts of the eigenvector equation on the mean-zero space. -/
def mode (P : Kernel X) (μ : X → ℝ) (a x y : ℝ) : Prop :=
  ∃ f g, avg μ f = 0 ∧ avg μ g = 0 ∧ (∃ i, f i ≠ 0 ∨ g i ≠ 0) ∧
    (∀ i, a * (f i - P f i) = x * f i - y * g i) ∧
    (∀ i, a * (g i - P g i) = y * f i + x * g i)

def restart (μ : X → ℝ) : Kernel X := fun f _ => avg μ f

end FiniteSpectrum

open FiniteSpectrum

namespace FiniteSpectrumChallenge

theorem spanBound {X : Type} [Fintype X] {P : Kernel X} {μ g f : X → ℝ}
    (hp : Stationary P μ) (hg : Binary g) {L : ℝ} (hf : ∀ x y, f x - f y ≤ L) :
    energy P μ g f ≤ L * energy P μ g g := by sorry

theorem traceLower {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {k : ℝ}
    (hp : Stationary P μ) (hk : lower P μ k) :
    ((Fintype.card X : ℝ) - 1) * k ≤ exitSum P := by sorry

theorem column {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ} {G : X → X → ℝ}
    (hp : Stationary P μ) (hG : Green P μ G) {x y : X} (hne : x ≠ y) :
    G x y < G y y := by sorry

theorem greenSpan {X : Type} [Fintype X] {P : Kernel X} {μ g : X → ℝ}
    {G : X → X → ℝ} (hp : Stationary P μ) (hG : Green P μ G)
    (hg : Binary g) (x y : X) :
    let f := fun a => ∑ z, g z * G a z
    f x - f y ≤ tr G ∧ (2 < Fintype.card X → f x - f y < tr G) := by sorry

theorem kemeny {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}
    {G : X → X → ℝ} {k : ℝ} (hp : Stationary P μ) (hG : Green P μ G)
    (hk : exactCut P μ k) :
    1 ≤ k * tr G ∧ (2 < Fintype.card X → 1 < k * tr G) := by sorry

theorem disk {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) {k : ℝ}
    (hk : 0 < k) (hne : ∀ i, 0 < (a i)^2 + (b i)^2)
    (htr : 1 ≤ k * ∑ i, a i / ((a i)^2 + (b i)^2)) :
    ∃ i, (a i)^2 + (b i)^2 ≤ d * k * a i ∧
      (1 < k * ∑ j, a j / ((a j)^2 + (b j)^2) →
        (a i)^2 + (b i)^2 < d * k * a i) := by sorry

theorem finiteTime {X : Type} [Fintype X] {P : Kernel X} {μ : X → ℝ}
    {d : ℕ} {r : ℝ} (hp : Stationary P μ) (hf : forgets P d)
    (hs : ∀ g, Binary g → ∀ t < d, ∀ x y, (P^[t] g) x - (P^[t] g) y ≤ r^t)
    (g : X → ℝ) (hg : Binary g) :
    spread μ g ≤ duration d r * energy P μ g g := by sorry

theorem clockForgets {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (r : ℝ) (B : (Sites d l → ℝ) → ℝ) :
    forgets (step r B) d := by sorry

theorem ageStationary {d : ℕ} {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Stationary (age (d := d) r) (weights r) := by sorry

theorem ageCut {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    exactCut (age (d := d) r) (weights r) (1 / duration d r) := by sorry

theorem prescribed {d : ℕ} {k a : ℝ} (hk : 0 < k) (ha : k < a)
    (hd : a < d * k) :
    ∃ r, 0 < r ∧ r < 1 ∧ Stationary (age (d := d) r) (weights r) ∧
      forgets (age (d := d) r) d ∧ exactCut (age (d := d) r) (weights r) (k / a) := by sorry

theorem escape {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ (d : ℕ) (a : ℝ) (P : Kernel (Sites d 1)) (μ : Sites d 1 → ℝ),
      0 < d ∧ k < a ∧ M < a ∧ Stationary P μ ∧ forgets P d ∧ exactCut P μ (k / a) := by sorry

theorem clockStationary {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    Stationary (clock (d := d) (l := l)) uniform := by sorry

theorem clockCut {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    let g : Sites d l → ℝ := initial
    avg uniform g = (d : ℝ) / ((d : ℝ) + l) ∧
      energy clock uniform g g = ratio l / ((d : ℝ) + l) := by sorry

theorem clockExpansion {d l : ℕ} (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1) :
    let g : Sites d l → ℝ := initial
    Stationary (clock (d := d) (l := l)) uniform ∧
      forgets (clock (d := d) (l := l)) d ∧ Binary g ∧
      0 < avg uniform g ∧ avg uniform g ≤ 1 / 2 ∧
      energy clock uniform g g ≤ 2 / ((d : ℝ) + l) * avg uniform g := by sorry

theorem clockMinimum {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {g : Sites d l → ℝ} (hg : Binary g) (hn : ∃ x y, g x ≠ g y) :
    ratio l / ((d : ℝ) + l) ≤ energy clock uniform g g := by sorry

theorem clockExact {d l : ℕ} (hd : 0 < d) (h₁ : d ≤ l) (h₂ : l ≤ d+1) :
    exactCut (clock (d := d) (l := l)) uniform
      (((d : ℝ) + l) / ((d : ℝ) * (l+1))) := by sorry

theorem spectralPoint {X : Type} [Fintype X] [Nontrivial X]
    {P : Kernel X} {μ : X → ℝ} {d : ℕ} (hp : Stationary P μ)
    (hf : forgets P d) (a x y : ℝ) :
    mode P μ a x y ↔ x = a ∧ y = 0 := by sorry

theorem restartUnit {X : Type} [Fintype X] [Nontrivial X]
    {μ : X → ℝ} (hp : ∀ x, 0 < μ x) (hn : ∑ x, μ x = 1) :
    Stationary (restart μ) μ ∧ exactCut (restart μ) μ 1 ∧ forgets (restart μ) 1 := by sorry

theorem realize {d : ℕ} {k a : ℝ} (hd : 0 < d) (hk : 0 < k)
    (ha : k ≤ a) (hu : a = k ∨ a < d * k) :
    ∃ (P : Kernel (Sites d 1)) (μ : Sites d 1 → ℝ),
      Stationary P μ ∧ exactCut P μ (k / a) ∧
        ∀ x y, mode P μ a x y ↔ x = a ∧ y = 0 := by sorry

end FiniteSpectrumChallenge
