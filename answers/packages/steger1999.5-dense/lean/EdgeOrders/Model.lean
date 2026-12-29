module

public import EdgeOrders.Contact
public import EdgeOrders.RankPaths

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {E : Type} [DecidableEq E] {A : Finset E}

theorem project_inter (S T : Finset ↥A) : project A (S ∩ T) = project A S ∩ project A T :=
  map_inter _ _

theorem project_erase (S : Finset ↥A) (e : ↥A) :
    project A (S.erase e) = (project A S).erase e.val :=
  map_erase (Function.Embedding.subtype (· ∈ A)) S e

theorem project_diff (S T : Finset ↥A) : project A (S \ T) = project A S \ project A T :=
  map_sdiff _ _

theorem project_compl (S : Finset ↥A) : project A Sᶜ = A \ project A S := by
  change project A (univ \ S) = _
  rw [project_diff, project_univ]

variable {V : Type} [LinearOrder V]

theorem siteH_project (G : Finset (V × V)) (e : ↥G) : project G (siteH G e) = interaction G e := by
  rw [project, siteH, subtype_map]
  refine filter_true_of_mem (fun i hi => ?_)
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hv).1

theorem project_neighbor (G : Finset (V × V)) (S : Finset ↥G) (e : ↥G) :
    (siteH G e ∩ S).card = (interaction G e.val ∩ project G S).card := by
  rw [← project_card, project_inter, siteH_project]

variable [Fintype V]

omit [Fintype V] in
theorem project_charge (G : Finset (V × V)) (S T : Finset ↥G) :
    (∑ i ∈ T, siteCharge G S i) = ∑ e ∈ project G T, ways (project G S) e :=
  (project_sum G T _).symm

/-- The interaction hypotheses hold for every simple regular target. -/
theorem graphModel (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    controlled (2*d*(d+1)) (siteH G) (siteDeficit G) (siteCharge G) := by
  have he : (fun a b : ↥G => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥G) := Subsingleton.elim _ _
  unfold controlled
  rw [he]
  constructor
  · intro e
    rw [← project_card, siteH_project]
    exact interactionSize _ d hr e.val
  constructor
  · intro S
    have hs := project_subset G S
    obtain ⟨h₁,h₂⟩ := chargeBudget G _ d hr hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (sum_nonneg (fun e _ => ways_nonneg _ _)).trans h₁
    · have hpart := pairPartition G _ hg hs
      have ha := remainingLower G _ hg hs
      rw [pairCount, project_card] at hpart
      rw [project_card] at ha
      unfold siteDeficit
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
    · have hstar := interactionStar G _ hg hs
      rw [project_sum] at hstar
      simpa only [project_neighbor, project_erase, siteDeficit] using hstar
    · intro e
      refine ⟨ways_nonneg _ _, (h₂ _).trans ?_⟩
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · rw [project_charge, project_compl]
      exact h₁
  · intro S T hst
    have hh := interactionCost G _ _ hg (project_subset G S) (project_subset G T)
      (by simpa only [project_card] using hst)
    rw [← project_diff, project_sum, ← project_diff] at hh
    simpa only [project_neighbor, project_charge, siteDeficit] using hh

end EdgeOrders
