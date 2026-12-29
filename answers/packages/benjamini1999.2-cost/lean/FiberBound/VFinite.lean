module

public import FiberBound.VReturns
public import FiberBound.VPrograms
public import FiberBound.Components

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

open Patch

/-- Companion Lemma 7 `lem:coneCriterion`.
Feasible potentials characterize the upper bounds on mean degrees of finite sets. -/
theorem coneCriterion {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) (t : ℝ) :
    t ∈ finiteProgram R B ↔ ∀ x ∈ finiteScores R, x ≤ t := by
  rw [scores_iff he hb]
  exact ⟨fun ⟨_,h⟩ _ hf => potential_upper h hf,fun h => potential_exists h⟩

/-- Companion Proposition 8 `prop:finiteExact`.
A rational minimizing potential certifies the finite threshold and the boundary infimum. -/
theorem finiteExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (a : ℚ) (U : Dir A → Mask B H → ℚ),
      potential R B a (fun d s => U d s) ∧ IsLeast (finiteProgram R B) a ∧
      IsLUB (finiteScores R) (a:ℝ) ∧ IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) := by
  have hc (t) : t ∈ finiteProgram R B ↔ t ∈ upperBounds (finiteScores R) :=
    coneCriterion R e S he B hb t
  have hn : (finiteProgram R B).Nonempty := ⟨_,(hc _).mpr he.1.score_le⟩
  let K : Finset (Site A H) := {e 1}
  let c := (∑ v ∈ K, induced R K v) / K.card
  have hl : c ∈ finiteScores R := ⟨K,singleton_nonempty _,rfl⟩
  have hm : BddBelow (finiteProgram R B) :=
    ⟨c,fun t ht => (hc _).mp ht hl⟩
  obtain ⟨a,U,hU,ha⟩ := LP.rational_cone R B hn hm
  have h : IsLUB (finiteScores R) (a:ℝ) :=
    ⟨(hc _).mp ha.1,fun t ht => ha.2 ((hc _).mpr ht)⟩
  exact ⟨a,U,hU,ha,h,(isoperimetry R e S he.1 _).mp h⟩

end Virtual

end FiberBound
