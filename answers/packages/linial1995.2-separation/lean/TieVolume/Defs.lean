module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open MeasureTheory Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TieVolume

abbrev Coord (d : ℕ) := Fin d → ℝ
abbrev Space (k l : ℕ) := Coord k × Coord k × Coord l

variable {d k l : ℕ}

def box (k : ℕ) (r : ℝ) : Set (Coord k) :=
  Set.Icc 0 (fun _ => r)

def chamber (k : ℕ) : Set (Coord k) :=
  {x | x ∈ box k 1 ∧ StrictMono x}

def chart (P : Set (Coord k)) (r : ℝ) (A B : Coord k →ₗ[ℝ] Coord k)
    (U : Space k l →ₗ[ℝ] Space k l) (v : Space k l) : Set (Space k l) :=
  (fun z => v + U ((A.prodMap (B.prodMap LinearMap.id)) z)) ''
    (chamber k ×ˢ P ×ˢ box l r)

def prefixGap (G : Fin (d+1) → Coord d → Prop) :=
  ∀ (i : Fin d) (c : Fin (d+1)) (x : Coord d), ∃ t : ℝ, ∀ y : Coord d,
    (∀ j, j < i → y j = x j) → y i = t → ¬ G c y

def hole (G : Fin (d+1) → Coord d → Prop) (i : Fin d)
    (c : Fin (d+1)) (s g : ℝ) :=
  ∀ x : Coord d, s < x i → x i < s + g → ¬ G c x

def tile (d : ℕ) (c : Fin (d+1)) (a : Fin d → ℤ) : Set (Coord d) :=
  {x | ∀ i, (c.val : ℝ) + (d+1 : ℝ) * a i ≤ (d : ℝ) * x i ∧
    (d : ℝ) * x i ≤ (c.val : ℝ) + (d+1 : ℝ) * a i + d}

end TieVolume
-- END SHARED DEFINITIONS
