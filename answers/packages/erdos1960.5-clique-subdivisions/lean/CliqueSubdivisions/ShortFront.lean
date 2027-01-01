module

public import CliqueSubdivisions.ShortBase

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {D T d h : ℕ} {a : α} {i j : I}

structure Ready (D T : ℕ) (f : I → V) (root : α → I) (P : Ω → I → I)
    (H : Finset Ω) (R U : Finset I) (L : V → Option α) (F : α → Finset I) : Prop where
  law : Arms.Law P H R
  sub : U ⊆ R
  full : ∀ i ∈ U, Arms.fibre f (f i) ⊆ U
  many : ∀ i ∈ U, 2 ≤ (Arms.fibre f (f i)).card
  few : ∀ i ∈ U, (Arms.fibre f (f i)).card ≤ D
  blank : ∀ i ∈ U, L (f i) = none
  fresh : ∀ i ∈ U, ∀ a, f i ≠ f (root a)
  clear : ∀ a, L (f (root a)) = none
  live : ∀ a, F a ⊆ R
  apart : ∀ a, Disjoint (F a) U
  distinct : ∀ a b, a ≠ b → Disjoint (F a) (F b)
  reached : ∀ ω ∈ H, ∀ a, ∀ i ∈ F a, Trace f root (P ω) L a T i

/-- The h pending slots outside S are in the next breadth-first layer. -/
def Layer (f : I → V) (root : α → I) (P : Ω → I → I) (H : Finset Ω)
    (L : V → Option α) (F : α → Finset I) (a : α) (d h : ℕ) :=
  ∃ S ⊆ F a, (F a).card = S.card + h ∧
    (∀ ω ∈ H, ∀ i ∈ S, Trace f root (P ω) L a d i) ∧
    (∀ ω ∈ H, ∀ i ∈ F a, Trace f root (P ω) L a (d+1) i)

end Short
end CliqueSubdivisions
