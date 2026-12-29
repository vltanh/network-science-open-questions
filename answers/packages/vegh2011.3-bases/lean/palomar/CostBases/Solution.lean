module

public import CostBases.Projection

public section
open Finset
open CostBases
open scoped Classical

namespace CostBasesChallenge

theorem obstruction :
    Connected 1 start ∧ (∀ u v : Vertex, u ≠ v → 0 < weight u + weight v) ∧
    Fresh short ∧ Fresh long ∧ Connected 2 (start ∪ short) ∧ Connected 2 (start ∪ long) ∧
    cost short = 2 ∧ cost long = 2 ∧
    (∀ F : Graph, Connected 2 (start ∪ F) → 2 ≤ cost F) ∧
    (∑ v, degree short v) ≠ (∑ v, degree long v) := by
  exact CostBases.obstruction

theorem component (A : Type) [Fintype A] (f g : A → A)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (a : A) :
    ∃ T : Finset A, a ∈ T ∧ ClosedOn T f ∧ ClosedOn T g ∧
      #(fixedOn T f) + #(fixedOn T g) ≤ 2 := by
  exact CostBases.component A f g hf hg a

theorem exchange (A : Type) [Fintype A] (S : Finset A) (L : A → A → Prop)
    (w : A → ℝ) : Matroid.ExchangeProperty (Attained S L w) := by
  exact CostBases.exchange A S L w

theorem bases (A : Type) [Fintype A] (S : Finset A) (L : A → A → Prop)
    (w : A → ℝ) (hv : ∃ f, Valid S L f) :
    ∃ M : Matroid A, M.E = Set.univ ∧ ∀ B, M.IsBase B ↔ Attained S L w B := by
  exact CostBases.bases A S L w hv

theorem projection (A V : Type) [Fintype A] (M : Matroid A) (tag : A → V)
    (he : M.E = Set.univ) (hc : Clones M tag) :
    (∀ X Y : Set V, M.eRk (tag ⁻¹' (X ∩ Y)) + M.eRk (tag ⁻¹' (X ∪ Y)) ≤
      M.eRk (tag ⁻¹' X) + M.eRk (tag ⁻¹' Y)) ∧
    ∀ D : Set A, M.IsBase D ↔ D.encard = M.eRank ∧
      ∀ X : Set V, (D ∩ (tag ⁻¹' X)).encard ≤ M.eRk (tag ⁻¹' X) := by
  exact CostBases.projection A V M tag he hc

end CostBasesChallenge
