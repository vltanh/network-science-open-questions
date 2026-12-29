module

public import DisjointDensity.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Sum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type}

/-- An ordered edge weight, with a row for each source. -/
abbrev Kernel (V : Type) := V → V → ℝ

def rectangle (W : Kernel V) (S T : Finset V) := ∑ i ∈ S, ∑ j ∈ T, W i j

def form [Fintype V] (W : Kernel V) (f g : V → ℝ) :=
  ∑ i, ∑ j, W i j * (f i * g j)

def mark (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

def Stochastic [Fintype V] (W : Kernel V) :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧ ∀ i, ∑ j, W i j = 1

def CutBound [Fintype V] (H : Kernel V) (γ : ℝ) :=
  ∀ S : Finset V, 2 * rectangle H S Sᶜ ≤ γ * Fintype.card V

def Box (x : V → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Calibration (μ : ℝ) := 0 ≤ μ ∧ 9 ≤ 16 * (1 + μ) * (1 / 2 + μ)

def calibrated [Fintype V] (H R : Kernel V) (μ : ℝ) : Kernel V :=
  fun i j => H i j + 1 / (Fintype.card V : ℝ) + μ * R i j

def UpperWeight (W : Kernel V) (d : ℝ) :=
  ∀ S T : Finset V, Disjoint S T → rectangle W S T ≤ d * scale S T

def length₂ [Fintype V] (f : V → ℝ) := Real.sqrt (∑ i, f i ^ 2)

def Near [Fintype V] (A B : Kernel V) (δ : ℝ) :=
  ∀ f g : V → ℝ, |form A f g - form B f g| ≤ δ * length₂ f * length₂ g

def action [Fintype V] (W : Kernel V) (f : V → ℝ) (i : V) :=
  ∑ j, W i j * f j

def compose [Fintype V] (A B : Kernel V) : Kernel V :=
  fun i j => ∑ k, A i k * B k j

def uniform (V : Type) [Fintype V] : Kernel V :=
  fun _ _ => 1 / (Fintype.card V : ℝ)

def threeStep [Fintype V] (A B : Kernel V) := compose A (compose B A)

def sparse [Fintype V] (A B E R : Kernel V) (μ : ℝ) : Kernel V :=
  fun i j => threeStep A B i j + E i j + μ * R i j

def coeff : ℝ := (Real.sqrt 10 - 3) / 4

end DisjointDensity
