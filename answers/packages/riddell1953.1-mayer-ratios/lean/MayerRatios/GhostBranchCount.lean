module

public import MayerRatios.GhostDefs

@[expose] public section

namespace MayerRatios.Ghost.Branch

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {E : Finset (ι × ι)} {K F : Finset ι}

/-- Labels in K must be included, and labels outside F must be omitted. -/
def tally (E : Finset (ι × ι)) (K F : Finset ι) (n : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset ι).powersetCard n,
    if K ⊆ S ∧ S ⊆ F ∧ clean E S then (1:ℝ) else 0

lemma initial (t : Tree ι) (E : Finset (ι × ι)) :
    Ghost.count t E = tally E t.leavesᶜ univ := by
  funext n
  rw [Ghost.count,occupied,sum_filter,tally]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : t.leavesᶜ ⊆ S <;> simp [h]

omit [Fintype ι] in
lemma restrict_clean (h : clean E F) (hk : K ⊆ F) : clean E K :=
  fun i hi j hj => h i (hk hi) j (hk hj)

lemma empty_tally (h : ¬(K ⊆ F ∧ clean E K)) : tally E K F = 0 := by
  funext n
  refine sum_eq_zero fun S _ => ?_
  exact ite_eq_right fun a => h ⟨a.1.trans a.2.1,restrict_clean a.2.2 a.1⟩

lemma split (E : Finset (ι × ι)) (K F : Finset ι) (i : ι) :
    tally E K F = tally E K (F.erase i) + tally E (insert i K) F := by
  funext n
  rw [Pi.add_apply,tally,tally,tally,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∈ S <;> simp [subset_erase,insert_subset_iff,h]

lemma force_out {i : ι} (h : ∀ S, clean E S → K ⊆ S → i ∉ S) (F : Finset ι) :
    tally E K F = tally E K (F.erase i) := by
  funext n
  rw [tally,tally]
  refine sum_congr rfl fun S _ => ?_
  by_cases hk : K ⊆ S
  · by_cases hc : clean E S
    · simp [subset_erase,hk,hc,h S hc hk]
    simp [hk,hc]
  simp [hk]

omit [Fintype ι] in
/-- A conflict left among available labels has a free endpoint if K is clean.
The other endpoint can be forced or coincide with the first. -/
lemma find_conflict (hk : clean E K) (h : ¬clean E F) :
    ∃ i ∈ F, i ∉ K ∧ ∃ j ∈ F, ∀ S, clean E S → i ∈ S → j ∉ S := by
  unfold clean at h
  push Not at h
  obtain ⟨i,hi,j,hj,hij⟩ := h
  by_cases h : i ∈ K
  · exact ⟨j,hj,fun a => hk i h j a hij,i,hi,fun _ hc h₁ h₂ => hc i h₂ j h₁ hij⟩
  exact ⟨i,hi,h,j,hj,fun _ hc h₁ h₂ => hc i h₁ j h₂ hij⟩

lemma terminal (hk : K ⊆ F) (hc : clean E F) :
    tally E K F = block (#K,#F-#K) := by
  funext n
  rw [tally,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : ((univ : Finset ι).powersetCard n).filter
      (fun S => K ⊆ S ∧ S ⊆ F ∧ clean E S) = (F.powersetCard n).filter (K ⊆ ·) := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2.2.1,h.1.2⟩,h.2.1⟩,
      fun h => ⟨⟨subset_univ _,h.1.2⟩,h.2,h.1.1,restrict_clean hc h.1.1⟩⟩
  rw [he]
  by_cases h : #K ≤ n
  · rw [card_filter_powersetCard_subset K F n hk h]
    simp [block,h]
  have hz : (F.powersetCard n).filter (K ⊆ ·) = ∅ := by
    refine eq_empty_of_forall_notMem fun S hS => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
    exact h ((card_le_card h₂).trans_eq (mem_powersetCard.mp h₁).2)
  simp [hz,block,h]

end
end MayerRatios.Ghost.Branch
