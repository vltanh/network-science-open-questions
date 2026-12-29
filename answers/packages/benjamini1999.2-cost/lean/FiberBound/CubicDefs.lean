module

public import FiberBound.BondDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

/-- A decagon over each node of the tree. -/
abbrev Direction := Fin 5
abbrev Seat := Fin 10
abbrev TreeNode := Base Direction
abbrev Corner := TreeNode × Seat

/-- The port with index i consists of the positions 2i and 2i+3 modulo ten. -/
def port (u : Seat) : Direction :=
  ⟨(u.val / 2 + 4 * (u.val % 2)) % 5,Nat.mod_lt _ (by decide)⟩

/-- Edges of the decagon or a matching along a tree edge. -/
def joined (v w : Corner) : Prop :=
  (w.1 = v.1 ∧ (w.2 = v.2+1 ∨ w.2+1 = v.2)) ∨
  w = (step (port v.2) * v.1, v.2)

def cycleCount (M : Finset Seat) := #(M.filter fun u => u+1 ∈ M)

def fullPorts (M : Finset Seat) :=
  univ.filter fun i => #(M.filter fun u => port u = i) = 2

variable {G : Type} [Group G]

def decagonChart (e : G ≃ Corner) (S : Finset G) : Prop :=
  cayley joined e S ∧ ∀ x : TreeNode, ∃ g, move e g = shift x

/-- Root means under a finite uniform list of partitions permuted by translations. -/
def periodicDecagon (e : G ≃ Corner) : Set ℝ :=
  {b | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Corner → Finset Corner),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    b = (∑ ω, induced joined (C ω (e 1)) (e 1)) / Fintype.card Ω}

end Cubic

end FiberBound
