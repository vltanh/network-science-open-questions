module

public import FiberBound.BondDefs
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

/-- A free coordinate and an index of the coset. -/
abbrev Site (A H : Type) := FreeGroup A × H

/-- A finite window in the free coordinate containing the identity. -/
abbrev Window (A : Type) := {B : Finset (FreeGroup A) // (1 : FreeGroup A) ∈ B}

abbrev Dir (A : Type) := A × Bool
abbrev Slot {A : Type} (B : Window A) (H : Type) := B.val × H
abbrev Mask {A : Type} (B : Window A) (H : Type) := Slot B H → Bool

/-- Part identifiers and a possible outgoing direction for each identifier. -/
abbrev Tag {A : Type} (B : Window A) (H : Type) :=
  (Slot B H → Slot B H) × (Slot B H → Option (Dir A))

variable {A H G : Type}

def back (d : Dir A) : Dir A := (d.1, !d.2)

def letter (d : Dir A) : FreeGroup A := FreeGroup.mk [d]

/-- The shift subgroup of this Cayley chart contains the free right translations. -/
def treeChart [Group G] (R : Site A H → Site A H → Prop)
    (e : G ≃ Site A H) (S : Finset G) : Prop :=
  cayley R e S ∧ ∀ x : FreeGroup A, ∃ g, move e g = shift x

/-- The window covers the edges at its center and contains paths from the identity
to each of its elements, by right multiplication by letters. -/
def covers (R : Site A H → Site A H → Prop) (B : Window A) : Prop :=
  (∀ h v, R (1,h) v → v.1 ∈ B.val) ∧
  ∀ x ∈ B.val, Relation.ReflTransGen (fun u v : FreeGroup A =>
    v ∈ B.val ∧ ∃ d : Dir A, v = u * letter d) 1 x

/-- Root degrees of uniform finite lists of partitions permuted by translations. -/
def periodic [Group G] (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) : Set ℝ :=
  {b | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Site A H → Finset (Site A H)),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    b = (∑ ω, induced R (C ω (e 1)) (e 1)) / Fintype.card Ω}

variable {B : Window A}

def site (u : Slot B H) : Site A H := (u.1.val, u.2)

def center (B : Window A) (h : H) : Slot B H := (⟨1,B.property⟩, h)

/-- Occurrences of the same vertex in neighboring bags. -/
def overlap (d : Dir A) (u v : Slot B H) : Prop :=
  site u = shift (letter d) (site v)

def agree (d : Dir A) (s t : Mask B H) : Prop :=
  ∀ u v, overlap d u v → s u = t v

/-- Compatible identifiers agree up to a permutation on the overlap.
Exactly one end of each matched pair points across the tree edge. -/
def linkedTags (d : Dir A) (s t : Tag B H) : Prop :=
  ∃ π : Equiv.Perm (Slot B H), ∀ u v, overlap d u v →
    π (s.1 u) = t.1 v ∧ (s.2 (s.1 u) = some d ↔ t.2 (t.1 v) ≠ some (back d))

variable [Fintype H]

def volume (s : Mask B H) : ℕ := #(univ.filter fun h => s (center B h))

def edges (R : Site A H → Site A H → Prop) (s : Mask B H) : ℕ :=
  ∑ h : H, if s (center B h) then #(univ.filter fun u : Slot B H =>
    R (1,h) (site u) ∧ s u) else 0

def reward (R : Site A H → Site A H → Prop) (s : Tag B H) : ℕ :=
  ∑ h : H, #(univ.filter fun u : Slot B H =>
    R (1,h) (site u) ∧ s.1 u = s.1 (center B h))

def score (R : Site A H → Site A H → Prop) (t : ℝ) (s : Mask B H) : ℝ :=
  edges R s - t * volume s

variable [Fintype A]

/-- Feasibility of the potential inequalities at a proposed finite score bound.
An incoming direction at the top of a cone specifies its missing neighbor. -/
def potential (R : Site A H → Site A H → Prop) (B : Window A)
    (t : ℝ) (U : Dir A → Mask B H → ℝ) : Prop :=
  (∀ d, 0 ≤ U d (fun _ => false)) ∧
  (∀ d s (f : Dir A → Mask B H), (∀ i ≠ d, agree i s (f i)) →
    score R t s + ∑ i ∈ univ.erase d, U (back i) (f i) ≤ U d s) ∧
  (∀ s (f : Dir A → Mask B H), (∀ i, agree i s (f i)) →
    score R t s + ∑ i, U (back i) (f i) ≤ 0)

/-- Thresholds certified by the finite linear inequalities on cones. -/
def finiteProgram (R : Site A H → Site A H → Prop) (B : Window A) : Set ℝ :=
  {t | ∃ U, potential R B t U}

/-- One-site probabilities and edge frequencies in the positive directions. -/
def balanced (w : Tag B H → ℝ) (p : A → Tag B H → Tag B H → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
  (∀ a s t, 0 ≤ p a s t) ∧
  (∀ a s t, ¬ linkedTags (a,true) s t → p a s t = 0) ∧
  (∀ a s, ∑ t, p a s t = w s) ∧
  (∀ a t, ∑ s, p a s t = w t)

def value (R : Site A H → Site A H → Prop) (w : Tag B H → ℝ) : ℝ :=
  (∑ s, w s * reward R s) / Fintype.card H

/-- Scores in the finite linear program of oriented bag partitions. -/
def invariantProgram (R : Site A H → Site A H → Prop) (B : Window A) : Set ℝ :=
  {b | ∃ w p, balanced w p ∧ b = value R (B := B) w}

end Virtual

end FiberBound
