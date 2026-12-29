module

public import StarGap.IncidenceDefs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

open MeasureTheory

variable {G Ω : Type} [AddCommGroup G]

/-- The finite-region definition of the critical probability in the component of
the origin of the double cover. The default in the absence of percolation is one. -/
def pBond (N : Finset G) : ℝ :=
  sInf (insert (1:ℝ) {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ Λ : Finset G, 0 ∉ Λ → ε ≤ regionProb N Λ r})

/-- Paths may repeat edges and vertices. It suffices that their range is infinite. -/
def escapes (N : Finset G) (x : ℕ → G) : Prop :=
  x 0 = 0 ∧ (∀ n, x (n+1) - x n ∈ N) ∧ ∀ S : Finset G, ∃ n, x n ∉ S

def usesEdge (x : ℕ → G) (e : Sym2 G) : Prop := ∃ n, s(x n, x (n+1)) = e

/-- At least k distinct common unoriented edges. -/
def shared (X : Ω → ℕ → G) (k : ℕ) : Set (Ω × Ω) :=
  {z | ∃ F : Finset (Sym2 G), k ≤ #F ∧
    ∀ e ∈ F, usesEdge (X z.1) e ∧ usesEdge (X z.2) e}

/-- Measurable sampling and exponential intersection tails for independent copies. -/
def pathLaw [MeasurableSpace Ω] (μ : Measure Ω) (N : Finset G)
    (X : Ω → ℕ → G) (θ K : ℝ) : Prop :=
  (∀ ω, escapes N (X ω)) ∧
  (∀ n y, MeasurableSet {ω | X ω n = y}) ∧
  (∀ k : ℕ, (μ.prod μ).real (shared X k) ≤ K * θ^k)

/-- Optimal rate, allowing arbitrary probability spaces and paths of infinite range. -/
def pEIT (N : Finset G) : ℝ :=
  sInf (insert (1:ℝ) {θ : ℝ | 0 < θ ∧ θ < 1 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → ℕ → G) (K : ℝ), 0 < K ∧ pathLaw μ N X θ K})

/-- Standard generators of the integer lattice. -/
def latticeSteps (d : ℕ) : Finset (Fin d → ℤ) :=
  let dirs := univ.image (fun i : Fin d => Pi.single i (1:ℤ))
  dirs ∪ dirs.image Neg.neg

/-- The observed interior incidences of a path, with black endpoints selected by C. -/
def observed (N Λ : Finset G) (C : G → Prop) (x : ℕ → G) : Λ → Finset G :=
  fun u => (region N Λ u).filter (fun v => C u.val ∧ usesEdge x s(u.val,v))

end StarGap
