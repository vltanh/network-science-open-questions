module

public import FiberBound.VDefs

public section

open Finset FiberBound FiberBound.Virtual
open scoped Classical

namespace FiberBoundChallenge

theorem windowExists {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) : ∃ B : Window A, covers R B := by sorry

theorem coneCriterion {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) (t : ℝ) :
    t ∈ finiteProgram R B ↔ ∀ x ∈ finiteScores R, x ≤ t := by sorry

theorem finiteExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (a : ℚ) (U : Dir A → Mask B H → ℚ),
      potential R B a (fun d s => U d s) ∧ IsLeast (finiteProgram R B) a ∧
      IsLUB (finiteScores R) (a:ℝ) ∧ IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) := by sorry

theorem tagFrequencies {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    lawScores R e ⊆ invariantProgram R B := by sorry

theorem phaseCut {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B)
    (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ)
    (hp : balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ periodic R e, value R (B := B) (fun s => w s) - ε < z := by sorry

theorem invariantExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = value R (B := B) (fun s => w s) ∧ IsGreatest (invariantProgram R B) b ∧
      IsLUB (periodic R e) b ∧ IsLUB (lawScores R e) b ∧ IsLUB (bondScores R e S) b := by sorry

theorem virtuallyFree {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (u : FreeGroup A →* G) (g : H → G)
    (hg : Function.Bijective (fun v : Site A H => u v.1 * g v.2))
    (S : Finset G) (hs : 1 ∉ S) (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (ht : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (B : Window A) (a b : ℚ),
      (∀ x j, e.symm (x,j) = u x⁻¹ * g j) ∧ treeChart R e S ∧ covers R B ∧
      IsLeast (finiteProgram R B) a ∧ IsGreatest (invariantProgram R B) b ∧
      IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (periodic R e) b ∧ IsLUB (bondScores R e S) b := by sorry

end FiberBoundChallenge
