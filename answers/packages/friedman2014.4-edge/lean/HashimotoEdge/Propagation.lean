module

public import HashimotoEdge.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

private theorem finiteGap (X : Set ℝ) (x : ℝ) (h : X.Finite) : Gap X x := by
  induction X, h using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a X _ _ ih =>
    obtain ⟨ε,hε,he⟩ := ih
    by_cases h : x < a
    · refine ⟨min ε (a-x), lt_min hε (sub_pos.mpr h), ?_⟩
      intro y hy hl
      rcases Set.mem_insert_iff.mp hy with rfl|hy
      · linarith [min_le_right ε (y-x)]
      · linarith [he y hy hl, min_le_left ε (a-x)]
    refine ⟨ε,hε,?_⟩
    intro y hy hl
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · exact (h hl).elim
    exact he y hy hl

/-- A right gap preserves infinitely many points of an approaching family. See `lem:exclude`. -/
theorem exclude (X B : Set ℝ) (x : ℝ) (ha : Across X x) (hg : Gap B x) :
    (X \ B).Infinite := by
  intro hf
  obtain ⟨a,h1,h2⟩ := hg
  obtain ⟨b,h3,h4⟩ := finiteGap _ x hf
  obtain ⟨y,hy,hx,hl⟩ := ha (min a b) (lt_min h1 h3)
  have hb : y ∉ B := fun h => by linarith [h2 y h hx, min_le_left a b]
  linarith [h4 y ⟨hy,hb⟩ hx, min_le_right a b]

/-- Successive right accumulations supply fresh points at every higher order. See `lem:cascade`. -/
theorem cascade (B S : ℕ → Set ℝ) (L n : ℕ) (hl : L < n)
    (h₀ : (fresh B S L).Nonempty)
    (hg : ∀ j ≥ L, ∀ x ∈ fresh B S j, Gap (B j) x)
    (ha : ∀ j ≥ L, ∀ x ∈ fresh B S j, Across (S (j+1)) x) :
    (fresh B S n).Infinite := by
  have next (j : ℕ) (hj : L ≤ j) (h : (fresh B S j).Nonempty) :
      (fresh B S (j+1)).Infinite := by
    obtain ⟨x,hx⟩ := h
    exact exclude _ _ x (ha j hj x hx) (hg j hj x hx)
  induction n, hl using Nat.le_induction with
  | base => exact next L le_rfl h₀
  | succ n hn ih => exact next n (by omega) ih.nonempty

end HashimotoEdge
