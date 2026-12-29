module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DisjointDensity

variable {V C : Type}

abbrev Arc (V : Type) := V → V → Prop

def Simple (H : Arc V) := (∀ u, ¬ H u u) ∧ ∀ u v, H u v → H v u

def edges (H : Arc V) (S T : Finset V) := #((S ×ˢ T).filter fun p => H p.1 p.2)

def missing (H : Arc V) (S T : Finset V) := #((S ×ˢ T).filter fun p => ¬ H p.1 p.2)

def scale (S T : Finset V) := Real.sqrt ((#S : ℝ) * #T)

def density (H : Arc V) (S T : Finset V) := (edges H S T : ℝ) / scale S T

def Upper (H : Arc V) (d : ℝ) :=
  ∀ S T : Finset V, Disjoint S T → (edges H S T : ℝ) ≤ d * scale S T

def blow (C : Type) (H : Arc V) : Arc (V × C) := fun p q => H p.1 q.1

abbrev Copies (V : Type) := V × Option V × Bool
abbrev Point (V : Type) := V × Copies V

def active (H : Arc V) (x : Point V) := H x.1 x.2.1 ∧ x.2.2.1 = none

def mate (x : Point V) : Point V := (x.1,x.2.1,x.2.2.1,!x.2.2.2)
def across (x : Point V) : Point V := (x.2.1,x.1,x.2.2)

def build (H : Arc V) (x y : Point V) :=
  (x.1 ≠ y.1 ∧ ¬ (active H x ∧ y = across x)) ∨ (active H x ∧ y = mate x)

def block [Fintype V] (S : Finset V) := S ×ˢ (univ : Finset (Copies V))

def width (V : Type) [Fintype V] := Fintype.card (Copies V)

def half (V : Type) [Fintype V] := (Fintype.card V / 2) * width V

def Meets (M B : ℕ) (z : ℝ) := (M : ℝ)^2 ≤ 2 * B + M * z

def Bisects [Fintype V] (H : Arc V) (B : ℕ) :=
  ∃ X : Finset V, 2 * #X = Fintype.card V ∧ edges H X Xᶜ ≤ B

def Accepts (H : Arc V) (M B : ℕ) :=
  ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ Meets M B (density H S T)

def sample (A : Finset (V × C)) (f : V → C) [Fintype V] :=
  univ.filter fun v => (v,f v) ∈ A

end DisjointDensity
-- END SHARED DEFINITIONS
