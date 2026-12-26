module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OrderedFlags

open Module

/-- A flag consists of a vector and a functional taking value one on it. -/
abbrev Flag (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  {p : V × Dual F V // p.2 p.1 = 1}

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {t n : ℕ}

/-- One-way incidence of an earlier flag with a later flag. -/
def Arc (p z : Flag F V) : Prop :=
  p.val.2 z.val.1 = 1 ∧ z.val.2 p.val.1 ≠ 1

def Consistent (f : Fin t → Flag F V) : Prop :=
  ∀ i j, i < j → ¬Arc (f i) (f j)

/-- The undirected graph on the positions of an ordered stream. -/
def flagGraph (f : Fin n → Flag F V) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ Arc (f i) (f j)) ∨ (j < i ∧ Arc (f j) (f i))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by simp at h⟩

/-- A witness against a guaranteed clique of order `t` in the source convention. -/
def Counterexample (s t n : ℕ) : Prop :=
  ∃ C : SimpleGraph (Fin n), C.IndepSetFree s ∧ C.CliqueFree t

end OrderedFlags

open OrderedFlags Module

namespace OrderedFlagsChallenge

theorem clique_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (f : Fin n → Flag F V) :
    (flagGraph f).CliqueFree (finrank F V + 1) := by sorry

theorem stream_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D m t : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (hm : q ≤ 2 ^ m) :
    Nat.card {f : Fin t → Flag F V // Consistent f} ≤
      (2 ^ D * q ^ D) ^ (8 * q * m * D) *
      (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t := by sorry

theorem finite_criterion {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D m t n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (hm : q ≤ 2 ^ m)
    (h : n.choose t * ((2 ^ D * q ^ D) ^ (8 * q * m * D) *
      (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t) <
      ((q ^ D - 1) * q ^ (D - 1)) ^ t) :
    Counterexample (D + 1) t n := by sorry

theorem uniform_bound {D m t n : ℕ} (hD : 2 ≤ D) (hm : 0 < m)
    (ht : 16 * 2 ^ m * m ^ 2 * D ≤ t)
    (hn : 2 ^ (8 * D) * n ≤ t * (2 ^ m) ^ (D - 1)) :
    Counterexample (D + 1) t n := by sorry

theorem ratio_bound {D t n : ℕ} (hD : 2 ≤ D) (ht : 0 < t)
    (hn : 2 ^ (8 * D) * n * (32 * D * (max 1 (Nat.log 2 (t / D))) ^ 2) ^ (D - 1) ≤
      t ^ D) :
    Counterexample (D + 1) t n := by sorry

theorem distinct_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (f : Fin n → Flag F V) (hf : Function.Injective f) (hc : Consistent f) :
    18 * n ≤ (65 * D - 94) * q ^ D := by sorry

theorem line_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (f : Fin n → Flag F V) (hf : Function.Surjective f) :
    ¬(flagGraph f).IndepSetFree ((q - 1) * q ^ (D - 1)) := by sorry

theorem projective_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D + 1) (hD2 : 2 ≤ D)
    (b : Fin n → V) (a : Fin n → Dual F V)
    (hb : ∀ i, b i ≠ 0) (ha : ∀ i, a i ≠ 0) (h : ∀ i, a i (b i) = 0)
    (hd : ∀ i j, ∀ c d : F, b i = c • b j → a i = d • a j → i = j)
    (hc : ∀ i j, i < j → a i (b j) = 0 → a j (b i) = 0) :
    18 * n * (q - 1)^2 ≤ (65 * D - 94) * (q^(D+1) - 1) * q := by sorry

end OrderedFlagsChallenge
