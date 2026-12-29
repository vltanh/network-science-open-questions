module

public import StarGap.PathDefs
public import StarGap.QuantDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {B V I C : Type}

/-- Eligible third neighbors for an ordered pair in the finite square condition. -/
def eligible (U : B → Finset V) (A Z : V → Prop) (x : B) (w z : V) :=
  (U x).filter (fun y => y ≠ w ∧ y ≠ z ∧
    (A y ∨ Z y ∨ ∃ u, u ≠ x ∧ w ∈ U u ∧ y ∈ U u))

def severalSquares (U : B → Finset V) (A Z : V → Prop) : Prop :=
  ∀ x, ∀ w ∈ U x, ∀ z ∈ U x, w ≠ z → 3 ≤ #(eligible U A Z x w z)

/-- Finite signed bound specialized to stars of degree six. -/
def sixBound (r t : ℝ) : Prop :=
  ∀ {V B I C : Type} [Fintype B] [Fintype I] (U : B → Finset V) (A Z : V → Prop),
  (∀ x, #(U x) = 6) → severalSquares U A Z →
  ∀ (P : I → B → Finset V) (extra : I → Finset C) (a : I → ℝ),
  (∀ i, trace U A Z (P i)) → ∑ i, a i = 1 →
  1 ≤ connectProb U A Z r * energy a t (contacts P extra)

/-- Number of connecting pairs, counted only when the empty state is disconnected. -/
def pairCount (U : Finset V) (P : Finset V → Prop) : ℝ :=
  if P ∅ then 0 else #(goodPairs U P)

/-- Incidences of connecting pairs in triples with more than one such pair. -/
def markedCount (U : Finset V) (P : Finset V → Prop) : ℝ :=
  if P ∅ then 0 else
    ∑ e ∈ goodPairs U P, ∑ F ∈ fan U e, hit (2 ≤ multiplicity U P F)

def patchRatio (t : ℝ) : ℝ := if t ≤ 3/10 then 9/10 else 7/10

def stepGap : ℝ := 1/1000000

end StarGap
