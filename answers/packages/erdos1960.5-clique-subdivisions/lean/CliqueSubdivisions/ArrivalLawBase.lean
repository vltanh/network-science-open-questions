module

public import CliqueSubdivisions.Orthants

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m : ℕ}

/-- Increment of all observations of the same degree starting at index i. -/
def jumpAt (D : Fin (m+1) → ℕ) (i j : Fin (m+1)) : ℕ :=
  if D i = D j ∧ i ≤ j then 1 else 0

/-- Cumulative counts on each degree separately. -/
def cumulative (D z : Fin (m+1) → ℕ) (j : Fin (m+1)) :=
  ∑ i, z i * jumpAt D i j

/-- Probability of an event for cumulative independent Poisson increments. -/
def arrivalMass (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ)
    (E : (Fin (m+1) → ℕ) → Prop) :=
  ∑' z : Fin (m+1) → ℕ, if E (cumulative D z) then poissonVector a z else 0

def truncate (D : Fin (m+1) → ℕ) (d : ℕ) (z : Fin (m+1) → ℕ) (i : Fin (m+1)) :=
  if D i ≤ d then z i else 0

def group (D : Fin (m+1) → ℕ) (j : Fin (m+1)) := univ.filter fun i => D i = D j

def Last (D : Fin (m+1) → ℕ) (j : Fin (m+1)) : Prop := ∀ i, D i = D j → i ≤ j

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]

def Recurrence (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ)
    (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ) : Prop :=
  ∀ j, Last D j → ∀ (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop),
    Tendsto (fun n =>
      (b+1:ℝ) * prob (w n) (fun x => X n x j = b+1 ∧ E (truncate D (D j) (X n x))) -
      ∑ i ∈ group D j, a i * prob (w n) (fun x =>
        X n x j = b ∧ E (truncate D (D j) (X n x) + jumpAt D i)))
      atTop (𝓝 0)

end Arrival
end CliqueSubdivisions
