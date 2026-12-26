module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The height and order model of rod integrals. A free unit interval at
one vertex gives a common denominator n! for the coarse chambers. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The signed height at i is h i minus n. -/
abbrev Heights (n : ℕ) := Fin n → Fin (2 * n + 1)

/-- Fine residues modulo the mesh size q. -/
abbrev Bins (n q : ℕ) := Fin n → Fin q

/-- Ranks of fractional parts, smallest first. -/
abbrev Ranks (n : ℕ) := Equiv.Perm (Fin n)

variable {n q : ℕ}

/-- The directed inequalities are tested on both orientations of each edge.
At the distance threshold, the higher cell must come first in fractional order. -/
def Compatible (G : SimpleGraph (Fin n)) (d : ℕ) (a : Fin n → ℕ) (π : Ranks n) : Prop :=
  ∀ i j, G.Adj i j → a i ≤ a j + d ∧ (a i = a j + d → π i < π j)

/-- Height and order choices in the free-anchor simplex decomposition. -/
def Chamber (G : SimpleGraph (Fin n)) (o : Fin n) (h : Heights n) (π : Ranks n) : Prop :=
  (h o).val = n ∧ Compatible G 1 (fun i => (h i).val) π

/-- Fine lattice coordinates shifted by the constant nq. -/
def mesh (h : Heights n) (b : Bins n q) (i : Fin n) : ℕ :=
  q * (h i).val + (b i).val

/-- A refined chamber with order inside the mesh cells. -/
def Refined (G : SimpleGraph (Fin n)) (o : Fin n)
    (h : Heights n) (b : Bins n q) (ρ : Ranks n) : Prop :=
  (h o).val = n ∧ Compatible G q (mesh h b) ρ

/-- Equality edges oriented toward the lower integer coordinate. -/
def Active (G : SimpleGraph (Fin n)) (q : ℕ) (a : Fin n → ℕ) (i j : Fin n) : Prop :=
  G.Adj i j ∧ a i = a j + q

/-- Each weak component of the active edges has at most r vertices. -/
def Small (G : SimpleGraph (Fin n)) (q : ℕ) (a : Fin n → ℕ) (r : ℕ) : Prop :=
  ∀ i, #{j | Relation.EqvGen (Active G q a) i j} ≤ r

/-- Coarse chamber count. -/
def count (G : SimpleGraph (Fin n)) (o : Fin n) : ℝ :=
  ∑ h : Heights n, ∑ π : Ranks n, if Chamber G o h π then (1 : ℝ) else 0

/-- Fine chamber count, dropping cells whose largest active component exceeds r. -/
def kept (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) : ℝ :=
  ∑ b : Bins n q, ∑ h : Heights n, ∑ ρ : Ranks n,
    if Refined G o h b ρ ∧ Small G q (mesh h b) r then (1 : ℝ) else 0

/-- Published convention with the anchor fixed at the upper endpoint
of the fractional interval, hence last in rank order. -/
def pinnedVolume (G : SimpleGraph (Fin n)) (o : Fin n) : ℝ :=
  (∑ π : Ranks n, if (π o).val = n - 1 then
    (∑ h : Heights n, if Chamber G o h π then (1 : ℝ) else 0) else 0) / (n - 1).factorial

/-- Exact unsigned unit-length volume in the chamber model. -/
def exactVolume (G : SimpleGraph (Fin n)) (o : Fin n) : ℝ :=
  count G o / n.factorial

/-- Truncated positive sum in the same normalization. -/
def approxVolume (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) : ℝ :=
  kept G o q r / ((q : ℝ) ^ n * n.factorial)

/-- Residue occupancy. -/
def load (b : Bins n q) (j : Fin q) : ℕ :=
  #{i | b i = j}

/-- All residue classes fit the cutoff. -/
abbrev Fits (b : Bins n q) (r : ℕ) : Prop :=
  ∀ j, load b j ≤ r

/-- Normalized number of overloaded residue words. -/
def overflow (n q r : ℕ) : ℝ :=
  (∑ b : Bins n q, if Fits b r then (0 : ℝ) else 1) / (q : ℝ) ^ n

/-- The least vertex labels each weak component of a relation. -/
def label (R : Fin n → Fin n → Prop) (i : Fin n) : Fin n :=
  (univ.filter (Relation.EqvGen R i)).min' ⟨i, mem_filter.mpr ⟨mem_univ _, .refl i⟩⟩

/-- The vertices given one label. Labels outside the image have empty blocks. -/
abbrev Block (c : Fin n → Fin n) (j : Fin n) := {i : Fin n // c i = j}

/-- Fraction of local permutations obeying the oriented constraints. -/
def extensionFraction (R : Fin n → Fin n → Prop) (c : Fin n → Fin n) (j : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Block c j),
    if ∀ i k : Block c j, R i k → (σ i).val < (σ k).val then (1 : ℝ) else 0) /
      (Fintype.card (Block c j)).factorial

/-- A retained cell contributes a product of extension fractions. -/
def cell (G : SimpleGraph (Fin n)) (o : Fin n) (h : Heights n) (b : Bins n q) (r : ℕ) : ℝ :=
  if (h o).val = n ∧ (∀ i j, G.Adj i j → mesh h b i ≤ mesh h b j + q) ∧
      Small G q (mesh h b) r then
    ∏ j, extensionFraction (Active G q (mesh h b)) (label (Active G q (mesh h b))) j
  else 0

/-- A sum over mesh assignments using only the local order counts. -/
def localVolume (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) : ℝ :=
  (∑ b : Bins n q, ∑ h : Heights n, cell G o h b r) / (q : ℝ) ^ n

/-- Cutoff in the concentration window for the largest residue occupancy. -/
def window (n q : ℕ) : ℕ :=
  ⌈(1 + Real.sqrt (18 * (q : ℝ) * Real.log q / n)) * (n / (q : ℝ))⌉₊

end

end RodIntegrals
