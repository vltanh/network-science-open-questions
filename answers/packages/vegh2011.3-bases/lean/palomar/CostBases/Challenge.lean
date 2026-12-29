module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CostBases

abbrev Vertex := Fin 5
abbrev Graph := Finset (Vertex × Vertex)

def start : Graph := {(0,1), (1,2), (2,3), (1,3), (2,4)}
def short : Graph := {(0,4)}
def long : Graph := {(0,3), (3,4)}

def neighbors (G : Graph) (s : Finset Vertex) : Finset Vertex :=
  univ.filter fun v => v ∉ s ∧ ∃ e ∈ G, (e.1 ∈ s ∧ e.2 = v) ∨ (e.2 ∈ s ∧ e.1 = v)

def Connected (k : ℕ) (G : Graph) :=
  ∀ s ∈ (univ : Finset Vertex).powerset, 0 < #s →
    #s + #(neighbors G s) = 5 ∨ k ≤ #(neighbors G s)

def Fresh (F : Graph) := ∀ e ∈ F, e.1 < e.2 ∧ e ∉ start

def degree (F : Graph) (v : Vertex) := #(F.filter fun e => e.1 = v ∨ e.2 = v)

def weight (v : Vertex) : ℕ := if v = 3 then 0 else 1

def cost (F : Graph) := ∑ v, weight v * degree F v

variable {A V : Type}

def Valid (S : Finset A) (L : A → A → Prop) (f : A → A) :=
  Function.Involutive f ∧ (∀ a, f a ≠ a → L a (f a)) ∧ ∀ a ∈ S, f a ≠ a

def moved [Fintype A] (f : A → A) := univ.filter fun a => f a ≠ a

def price [Fintype A] (w : A → ℝ) (f : A → A) := ∑ a ∈ moved f, w a

def Best [Fintype A] (S : Finset A) (L : A → A → Prop) (w : A → ℝ) (f : A → A) :=
  Valid S L f ∧ ∀ g, Valid S L g → price w f ≤ price w g ∧
    (price w f = price w g → #(moved f) ≤ #(moved g))

def Attained [Fintype A] (S : Finset A) (L : A → A → Prop) (w : A → ℝ) (B : Set A) :=
  ∃ f, Best S L w f ∧ B = ↑(moved f)

def ClosedOn (T : Finset A) (f : A → A) := ∀ u ∈ T, f u ∈ T

def fixedOn (T : Finset A) (f : A → A) := T.filter fun u => f u = u

def Clones (M : Matroid A) (tag : A → V) :=
  ∀ B, M.IsBase B → ∀ x ∈ B, ∀ y ∉ B, tag x = tag y → M.IsBase (insert y (B \ {x}))

end CostBases
-- END SHARED DEFINITIONS

open CostBases
open scoped Classical

namespace CostBasesChallenge

theorem obstruction :
    Connected 1 start ∧ (∀ u v : Vertex, u ≠ v → 0 < weight u + weight v) ∧
    Fresh short ∧ Fresh long ∧ Connected 2 (start ∪ short) ∧ Connected 2 (start ∪ long) ∧
    cost short = 2 ∧ cost long = 2 ∧
    (∀ F : Graph, Connected 2 (start ∪ F) → 2 ≤ cost F) ∧
    (∑ v, degree short v) ≠ (∑ v, degree long v) := by sorry

theorem component (A : Type) [Fintype A] (f g : A → A)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (a : A) :
    ∃ T : Finset A, a ∈ T ∧ ClosedOn T f ∧ ClosedOn T g ∧
      #(fixedOn T f) + #(fixedOn T g) ≤ 2 := by sorry

theorem exchange (A : Type) [Fintype A] (S : Finset A) (L : A → A → Prop)
    (w : A → ℝ) : Matroid.ExchangeProperty (Attained S L w) := by sorry

theorem bases (A : Type) [Fintype A] (S : Finset A) (L : A → A → Prop)
    (w : A → ℝ) (hv : ∃ f, Valid S L f) :
    ∃ M : Matroid A, M.E = Set.univ ∧ ∀ B, M.IsBase B ↔ Attained S L w B := by sorry

theorem projection (A V : Type) [Fintype A] (M : Matroid A) (tag : A → V)
    (he : M.E = Set.univ) (hc : Clones M tag) :
    (∀ X Y : Set V, M.eRk (tag ⁻¹' (X ∩ Y)) + M.eRk (tag ⁻¹' (X ∪ Y)) ≤
      M.eRk (tag ⁻¹' X) + M.eRk (tag ⁻¹' Y)) ∧
    ∀ D : Set A, M.IsBase D ↔ D.encard = M.eRank ∧
      ∀ X : Set V, (D ∩ (tag ⁻¹' X)).encard ≤ M.eRk (tag ⁻¹' X) := by sorry

end CostBasesChallenge
