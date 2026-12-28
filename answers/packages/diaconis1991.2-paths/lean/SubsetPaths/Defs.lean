module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SubsetPaths

/-- A path uses each directed edge at most once. -/
def load {Q E : Type} [Fintype Q] (path : Q → Finset E) (e : E) : ℕ :=
  ∑ q, if e ∈ path q then (path q).card else 0

def shell (k b j : ℕ) : ℕ := k.choose j * b.choose j

def avg {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ w, p w * f w

/-- Sum over choices of the marked vertices, averaged over pair orientations.
There are d vertices of each color and z monochromatic pairs in all. -/
def tally (d z : ℝ) : ℝ := d - z + z / 2 + (d-z) * (d-z-1) / (2 * (z+2))

/-- A test of a bounded set of coordinates. -/
def Reads {Ω X Y : Type} (σ : Ω → X → Y) (I : Finset X) (f : Ω → ℝ) : Prop :=
  (∀ w, |f w| ≤ 1) ∧ ∀ v w, (∀ i ∈ I, σ v i = σ w i) → f v = f w

/-- Linear combinations of local tests, charged by absolute coefficients. -/
inductive Cost {Ω X Y : Type} (σ : Ω → X → Y) : ℕ → ℝ → (Ω → ℝ) → Prop
  | basic {I f} (h : Reads σ I f) : Cost σ I.card 1 f
  | scale {d b f} (r : ℝ) (h : Cost σ d b f) :
      Cost σ d (|r| * b) (fun w => r * f w)
  | add {d b c f g} (h : Cost σ d b f) (k : Cost σ d c g) :
      Cost σ d (b+c) (fun w => f w + g w)
  | pad {d e b f} (h : Cost σ d b f) (hde : d ≤ e) : Cost σ e b f

def Mix {Ω X Y : Type} [Fintype Ω] (σ : Ω → X → Y) (p q : Ω → ℝ)
    (d : ℕ) (ε : ℝ) : Prop :=
  ∀ I : Finset X, I.card ≤ d → ∀ f, Reads σ I f → |avg q f - avg p f| ≤ ε

def score {Ω : Type} (D J M : Ω → ℝ) (w : Ω) : ℝ :=
  D w + 2 * J w / M w

end SubsetPaths
