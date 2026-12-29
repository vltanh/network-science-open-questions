module

public import FiberBound.VDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Marginal

open MeasureTheory

/-- Equality of cell labels on a finite list of sites. -/
abbrev Shape (I : Type) := I → I → Bool

variable {A H I V G : Type} {B : Window A}

def pattern (q : I → V) (C : V → Finset V) : Shape I :=
  fun i j => decide (q i ∈ C (q j))

def coded (T : H → I → Slot B H) (s : Tag B H) (h : H) : Shape I :=
  fun i j => decide (s.1 (T h i) = s.1 (T h j))

variable [Group G]

/-- Sites seen from every coset representative, expressed in a single bag. -/
def table (e : G ≃ Site A H) (q : I → G) (T : H → I → Slot B H) : Prop :=
  ∀ h i, site (T h i) = e (e.symm (1,h) * q i)

/-- Distributions on the observed cell pattern for invariant finite-cell laws. -/
def laws (e : G ≃ V) (q : I → G) : Set (Shape I → ℝ) :=
  {d | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (C : Ω → V → Finset V),
    IsProbabilityMeasure μ ∧ (∀ ω, cells (C ω)) ∧
    (∀ v, ∀ U : Set (Finset V), MeasurableSet {ω | C ω v ∈ U}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    ∀ o, d o = ∫ ω, if pattern (e ∘ q) (C ω) = o then 1 else 0 ∂μ}

/-- The same observations under uniform finite lists permuted by translations. -/
def finiteLaws (e : G ≃ V) (q : I → G) : Set (Shape I → ℝ) :=
  {d | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → V → Finset V),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    ∀ o, d o = (∑ ω, if pattern (e ∘ q) (C ω) = o then (1:ℝ) else 0) / Fintype.card Ω}

variable [Fintype H]

def weight (T : H → I → Slot B H) (s : Tag B H) (o : Shape I) : ℚ :=
  (#(univ.filter fun h => coded T s h = o) : ℚ) / Fintype.card H

variable [Fintype A]

/-- The rational projection of the one-site marginals after averaging over cosets. -/
def readout (T : H → I → Slot B H) (w : Tag B H → ℝ) (o : Shape I) : ℝ :=
  ∑ s, w s * weight T s o

def program (T : H → I → Slot B H) : Set (Shape I → ℝ) :=
  {d | ∃ w p, balanced w p ∧ d = readout T w}

/-- Expected score for an arbitrary signed rational test of the partition. -/
def payoffs [Fintype I] (c : Shape I → ℚ) (D : Set (Shape I → ℝ)) : Set ℝ :=
  (fun d => ∑ o, (c o:ℝ) * d o) '' D

end Marginal

end Virtual

end FiberBound
