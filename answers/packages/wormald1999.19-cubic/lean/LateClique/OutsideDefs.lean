module

public import LateClique.MomentDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN OUTSIDE MASS DEFINITIONS
namespace LateClique

variable {k K n : ℕ}

def occurrence (F : EdgeSet K) (f : Fin K ↪ Fin n) (G : Graph (Fin n)) : Prop :=
  (∀ x y, G (f x) (f y) ↔ adjacency F x y) ∧
  ∀ x v, G (f x) v → ∃ y, f y = v

abbrev Occurrences (F : EdgeSet K) (G : Graph (Fin n)) :=
  {f : Fin K ↪ Fin n // occurrence F f G}

def outsideSize (G : Graph (Fin n)) :=
  n - (univ.filter (onePiece G)).sup card

def shapes (d k : ℕ) := univ.filter (Target (k:=k) d)

def outsideMass (n d k : ℕ) :=
  process (V:=Fin n) d (fun G => regular d G ∧ outsideSize G = k) / finish n d

def outsideTail (n d k : ℕ) :=
  process (V:=Fin n) d (fun G => regular d G ∧ k ≤ outsideSize G) / finish n d

def outsideLabel (d : ℕ) (F : EdgeSet k) (G : Graph (Fin n)) : ℝ :=
  if regular d G ∧ outsideSize G = k then
    (Fintype.card (Occurrences F G):ℝ) / k.factorial else 0

def outsideShape (n d : ℕ) (F : EdgeSet k) :=
  run d (outsideLabel (n:=n) d F) (d*n / 2) emptyGraph / finish n d

end LateClique
-- END OUTSIDE MASS DEFINITIONS
