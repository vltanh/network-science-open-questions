module

public import CliqueSubdivisions.Orthants

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

/-- Weight for an incident set unchanged from probability p through probability q. -/
def incidentWeight {n : ℕ} (p q : ℝ) (A : Finset (Fin n)) : ℝ :=
  p ^ A.card * (1-q) ^ (n-A.card)

/-- A qualifying insertion whose intersection with the final cyclic set has size D. -/
def insertOK {n : ℕ} (D : ℕ) (V U W B : Finset (Fin n)) (C : Fin n → Fin n → Prop)
    (A : Finset (Fin n)) : Prop :=
  (A ∩ V).card < D ∧ (A ∩ U).card = D ∧ (A ∩ W).card = D ∧ Disjoint A B ∧
    (↑A : Set (Fin n)).Pairwise (fun x y => ¬ C x y)

/-- The supply threshold is crossed at observation i and all restrictions hold. -/
def insertTrack {n m : ℕ} (D : ℕ) (i : Fin (m+1)) (U B : Fin (m+1) → Finset (Fin n))
    (C : Fin (m+1) → Fin n → Fin n → Prop) (A : Finset (Fin n)) : Prop :=
  ∀ j, (D ≤ (A ∩ U j).card ↔ i ≤ j) ∧ Disjoint A (B j) ∧
    (↑A : Set (Fin n)).Pairwise (fun x y => ¬ C j x y)

/-- Increment of the limiting intensity from the preceding observation. -/
def insertionRate {m : ℕ} (D : ℕ) (i : Fin (m+1)) (r : Fin (m+1) → ℝ) : ℝ :=
  (r i ^ D - (if h : i = 0 then 0 else r (i.pred h).castSucc) ^ D) / D.factorial

end CliqueSubdivisions
