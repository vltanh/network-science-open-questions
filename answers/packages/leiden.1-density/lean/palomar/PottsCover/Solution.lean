module

public import PottsCover.Family

public section
open Finset
open PottsCover
open scoped Classical

namespace PottsCoverChallenge

theorem accounting {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V) :
    (∑ v ∈ C, slack G g C v) = 2 * score G g C := by
  exact PottsCover.accounting G g C

theorem inequalities {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hd : Dense G g C) :
    (∀ v ∈ C, 0 ≤ slack G g C v) ∧
    ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → 2 * (1-g) ≤ slack G g C u + slack G g C v := by
  exact PottsCover.inequalities G g C hd

theorem spanning {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hd : Dense G g C) :
    2 * (C.card - (1 : ℝ)) ≤ arcs G C C := by
  exact PottsCover.spanning G g C hg hd

theorem blockCost {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hlt : g < 1) (hd : Dense G g C) :
    (1-g) * (∑ v ∈ C, price G g C v) ≤ 2 * score G g C := by
  exact PottsCover.blockCost G g C hg hlt hd

theorem vertexCover {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    CostBound G g P := by
  exact PottsCover.vertexCover G g P hg hlt hp hd hn

theorem subsetCover {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hs : SubsetOptimal G g P) :
    CostBound G g P := by
  exact PottsCover.subsetCover G g P hg hlt hp hs

theorem charge {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (Q : Finset (Finset V)) (x : V → ℝ) (hg : 0 ≤ g) (hlt : g ≤ 1)
    (hq : IsPartition Q) (hx : Covers G x) :
    quality G g Q ≤ (1-g) * ∑ v, deg G univ v * x v := by
  exact PottsCover.charge G g Q x hg hlt hq hx

theorem comparison {V : Type} [Fintype V] (G : SimpleGraph V) (g Δ : ℝ)
    (P Q : Finset (Finset V)) (hg : 0 ≤ g) (hlt : g ≤ 1)
    (hq : IsPartition Q) (hc : CostBound G g P) (hΔ : 0 ≤ Δ)
    (hb : ∀ v, deg G univ v ≤ Δ) :
    quality G g Q ≤ 2 * Δ * quality G g P := by
  exact PottsCover.comparison G g Δ P Q hg hlt hq hc hΔ hb

theorem returned {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hd : Dense G g C) :
    (∑ v ∈ C, price G g C v) + arcs G C C ≤
      2 * ∑ v ∈ C, deg G C v * price G g C v := by
  exact PottsCover.returned G g C hg hd

theorem budget {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    ∃ x : V → ℝ, Covers G x ∧ (1-g) * (∑ v, x v) ≤ 2 * quality G g P ∧
      arcs G univ univ ≤ ∑ v, (2 * deg G univ v - 1) * x v := by
  exact PottsCover.budget G g P hg hlt hp hd hn

theorem edgeFloor {V : Type} [Fintype V] (G : SimpleGraph V) (g Δ : ℝ)
    (P Q : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P)
    (hq : IsPartition Q) (hΔ : 1 ≤ Δ) (hb : ∀ v, deg G univ v ≤ Δ) :
    quality G g Q ≤ (1-g) * (arcs G univ univ / 2) ∧
      (1-g) * (arcs G univ univ / 2) ≤ (2 * Δ - 1) * quality G g P := by
  exact PottsCover.edgeFloor G g Δ P Q hg hlt hp hd hn hq hΔ hb

theorem sharp (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    IsPartition pathParts ∧ SubsetOptimal path g pathParts ∧
    quality path g pathParts = 1-g ∧ ∀ x, Covers path x → 2 ≤ ∑ v, x v := by
  exact PottsCover.sharp g hg hlt

theorem exactFloor (n : ℕ) (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    IsPartition (starParts n) ∧ SubsetOptimal (doubleStar n) g (starParts n) ∧
    (∀ v, deg (doubleStar n) univ v ≤ (n:ℝ)+1) ∧
    deg (doubleStar n) univ (.inl true) = (n:ℝ)+1 ∧
    arcs (doubleStar n) univ univ / 2 = 2*(n:ℝ)+1 ∧
    quality (doubleStar n) g (starParts n) = 1-g := by
  exact PottsCover.exactFloor n g hg hlt

end PottsCoverChallenge
