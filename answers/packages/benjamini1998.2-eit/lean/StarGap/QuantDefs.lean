module

public import StarGap.IncidenceDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V B Ω : Type}

/-- Connecting triples. -/
def triples (U : Finset V) (P : Finset V → Prop) :=
  (U.powersetCard 3).filter P

/-- A triple offering two ways to connect. -/
def doubleTriples (U : Finset V) (P : Finset V → Prop) :=
  (triples U P).filter (fun F => multiplicity U P F = 2)

/-- The multiplicities that occur when a star has two disjoint colors. -/
def colors (U : Finset V) (P : Finset V → Prop) : Prop :=
  increasing P ∧ ¬ P ∅ ∧
  ∀ F ∈ triples U P, multiplicity U P F = 1 ∨ multiplicity U P F = 2

def linkedTilt (D ξ : ℝ) (links : Finset (Finset V)) (F : Finset V) : ℝ :=
  ξ / D + ξ * hit (F ∈ links)

/-- Total starting weight, with multiplicity, sent to an image of a local repair. -/
def preimageWeight (S : Finset Ω) (w : Ω → ℝ) (choices : Ω → Finset V)
    (repair : Ω → V → Ω) (z : Ω) : ℝ :=
  ∑ x ∈ S, w x * ∑ y ∈ choices x, hit (repair x y = z)

/-- Average over initial exterior data and an independent set of conditional stars. -/
def twoStage [Fintype B] (S : Finset Ω) (w : Ω → ℝ) (U : B → Finset V)
    (W : Ω → B → Finset V → ℝ) (f : Ω → (B → Finset V) → ℝ) : ℝ :=
  ∑ x ∈ S, w x * expectation U (W x) (f x)

end StarGap
