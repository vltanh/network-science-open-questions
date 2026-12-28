module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

variable {V E : Type}

/-- Vertex mass, killing flow and one conductance per undirected edge. -/
structure Network (V E : Type) where
  mass : V → ℝ
  loss : V → ℝ
  left : E → V
  right : E → V
  weight : E → ℝ
  massPos : ∀ i, 0 < mass i
  lossNonneg : ∀ i, 0 ≤ loss i
  weightNonneg : ∀ e, 0 ≤ weight e

def indicator (f : V → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

namespace Network

variable [Fintype V] [Fintype E] (G : Network V E)

def vol (g : V → ℝ) := ∑ x, G.mass x * g x

def flow (g : V → ℝ) :=
  (∑ e, G.weight e * |g (G.left e) - g (G.right e)|) + ∑ x, G.loss x * g x

def energy (f : V → ℝ) :=
  (∑ e, G.weight e * (f (G.left e) - f (G.right e))^2) + ∑ x, G.loss x * (f x)^2

/-- Unit rate budget with coefficient b for killing. -/
def budget (b : ℝ) : Prop := ∀ g : V → ℝ, (∀ x, 0 ≤ g x) →
  (∑ e, G.weight e * (g (G.left e) + g (G.right e))) +
    b * (∑ x, G.loss x * g x) ≤ G.vol g

def expands (h : ℝ) : Prop := ∀ g : V → ℝ, indicator g → h * G.vol g ≤ G.flow g

end Network

def arc (h : ℝ) := 1 - Real.sqrt (1 - h^2)

def lower (h : ℝ) := if h ≤ 4/5 then arc h else (4*h - 2) / 3

/-- A path has sites 0 through N. The last edge terminates at the boundary. -/
def forward (r : ℝ) := 1 / (1 + r^2)
def drift (r : ℝ) := (1 - r^2) / (1 + r^2)
def first (r : ℝ) := 1 / (1 - r^2)
def scale (r : ℝ) (i : ℕ) := 1 / (r^i)^2
def edge (r : ℝ) (i : ℕ) := forward r * scale r i

def volume (N : ℕ) (r : ℝ) (g : ℕ → ℝ) :=
  first r * g 0 + ∑ i ∈ range N, scale r (i+1) * g (i+1)

def boundary (N : ℕ) (r : ℝ) (g : ℕ → ℝ) (z : ℝ) :=
  (∑ i ∈ range N, edge r i * |g i - g (i+1)|) + edge r N * |g N - z|

def power (N : ℕ) (r : ℝ) (f : ℕ → ℝ) (z : ℝ) :=
  (∑ i ∈ range N, edge r i * (f i - f (i+1))^2) + edge r N * (f N - z)^2

def curve (r : ℝ) := (1 - r)^2 / (1 + r^2)

def trial (N : ℕ) (r : ℝ) : ℝ :=
  (N * curve r + forward r) / (N + first r)

/-- Total mass against functions on two branches and their common center. -/
def total (N : ℕ) (r L : ℝ) (f g : ℕ → ℝ) (z : ℝ) :=
  volume N r f + volume N r g + L * z

end FiniteCheeger
