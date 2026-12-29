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

open TieVolume
open scoped Classical

namespace TieVolumeChallenge

theorem orderedVolume (k : ℕ) :
    (k.factorial : ℝ) * volume.real (chamber k) ≤ 1 := by sorry

theorem chartVolume (k l : ℕ) (P : Set (Coord k)) (r : ℝ) (hr : 0 ≤ r)
    (A B : Coord k →ₗ[ℝ] Coord k)
    (U : Space k l →ₗ[ℝ] Space k l) (v : Space k l) (hU : |LinearMap.det U| = 1) :
    (k.factorial : ℝ) * volume.real (chart P r A B U v) ≤
      |LinearMap.det A| * |LinearMap.det B| * volume.real P * r^l := by sorry

theorem comparison (k l : ℕ) (ι : Type) [Fintype ι] (Q : Set (Coord k))
    (P : ι → Set (Coord k)) (A B : ι → Coord k →ₗ[ℝ] Coord k)
    (U : ι → Space k l →ₗ[ℝ] Space k l) (v : ι → Space k l)
    (r D N W : ℝ) (hr : 0 < r) (hd : 0 ≤ D)
    (hp : ∀ i, IsCompact (P i)) (hu : ∀ i, |LinearMap.det (U i)| = 1)
    (hb : ∀ i, |LinearMap.det (A i)| * |LinearMap.det (B i)| ≤ D)
    (hw : ∑ i, volume.real (P i) ≤ N * W)
    (hc : (Q ×ˢ box k r ×ˢ box l r) ≤ᵐ[volume]
      ⋃ i, chart (P i) r (A i) (B i) (U i) (v i)) :
    (k.factorial : ℝ) * volume.real Q * r^k ≤ D * N * W := by sorry

theorem distinctHoles (d : ℕ) (G : Fin (d+2) → Coord (d+1) → Prop)
    (hc : ∀ x, ∃ c, G c x) (hg : prefixGap G)
    (a b : Fin (d+2)) (hne : a ≠ b) (t : ℝ)
    (ha : ∀ x, x 0 = t → ¬ G a x) (hb : ∀ x, x 0 = t → ¬ G b x) : False := by sorry

theorem alignedBound (d : ℕ) (G : Fin (d+2) → Coord (d+1) → Prop)
    (hc : ∀ x, ∃ c, G c x) (hg : prefixGap G)
    (s : Fin (d+2) → ℝ) (t g : ℝ) (hp : 0 < g)
    (hs : ∀ c, s c ∈ Set.Icc t (t+1)) (hh : ∀ c, hole G 0 c (s c) g) :
    ((d : ℝ)+1) * g ≤ 1 := by sorry

theorem grids (d : ℕ) (hd : 0 < d) :
    (∀ x : Coord d, ∃ c a, x ∈ tile d c a) ∧
    (∀ c a, IsCompact (tile d c a)) ∧
    (∀ c a, ∀ x ∈ tile d c a, ∀ y ∈ tile d c a, dist x y ≤ 1) ∧
    ∀ c a b, a ≠ b → ∀ x ∈ tile d c a, ∀ y ∈ tile d c b, 1 / (d : ℝ) ≤ dist x y := by sorry

end TieVolumeChallenge
