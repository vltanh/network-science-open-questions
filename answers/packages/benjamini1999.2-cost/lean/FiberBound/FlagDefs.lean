module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- The bags of the incidence tree for q finite factors. -/
abbrev Bags (M Q : Type) [Group M] := Monoid.CoprodI (fun _ : Q => M)

abbrev Flag (M Q : Type) [Group M] := Bags M Q × Equiv.Perm Q

variable {Q : Type}

/-- At a fixed bag, a permutation chooses the image of a set of r labels. -/
def chosen (J : Finset Q) (σ : Equiv.Perm Q) : Finset Q := J.map σ.toEmbedding

/-- Traversing an incident point of label i moves to the bag b·x. -/
def hop {M : Type} [Group M] (i : Q) (b : M) : Bags M Q :=
  Monoid.CoprodI.of (i := i) (M := fun _ : Q => M) b

/-- Two flags in different bags are linked if they select a common point. -/
def joined {M : Type} [Group M] (J : Finset Q) (v w : Flag M Q) : Prop :=
  ∃ i : Q, i ∈ chosen J v.2 ∧ i ∈ chosen J w.2 ∧
    ∃ b : M, b ≠ 1 ∧ w.1 = hop i b * v.1

end FiberBound
