module

public import CliqueSubdivisions.FarRoute

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Simplicity Pivot Separation

namespace Branch

variable {s m n B D J : ℕ} {v : Word s m} {S : EdgeSet n}

/-- The smallest qualifying threshold contains the entire family of tails. -/
lemma small_tails (v : Word s m) (B : ℕ) :
    ∃ T : Finset (Fin s), T.card ≤ B ∧ ∀ d, (heavy v d).card ≤ B → heavy v d ⊆ T := by
  by_cases h : ∃ d, (heavy v d).card ≤ B
  · refine ⟨heavy v (Nat.find h),Nat.find_spec h,?_⟩
    intro d hd x hx
    exact mem_filter.mpr ⟨mem_univ _,(Nat.find_min' h hd).trans (mem_filter.mp hx).2⟩
  exact ⟨∅,by simp,fun d hd => (h ⟨d,hd⟩).elim⟩

lemma Records.excess_eq (h : Records v S) :
    (coreCost S:ℝ) - coreSurplus S = excess v := by
  rw [h.cost_eq,h.total,degreeCost,surplus,excess,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (h.low i)]
  push_cast
  ring

lemma tail_estimate (h : Records v S) (hd : ¬ hubs (D+1) 1 S)
    (hJ : 2*J+1 < 2*coreSize S+coreSurplus S) {T : Finset (Fin s)} (ht : T.card ≤ B) :
    avg (fun π => bit (∃ q ∈ T ×ˢ T, q.1 ≠ q.2 ∧ short v π q.1 q.2 J)) ≤
      shortBound B D J (2*(coreSize S:ℝ)+coreSurplus S) ((coreCost S:ℝ)-coreSurplus S) := by
  rw [h.volume] at hJ
  have he : 2*(coreSize S:ℝ)+coreSurplus S = 2*(m:ℝ) := by exact_mod_cast h.volume
  have hm : 0 < 2*(m:ℝ) - 2*J - 1 := by
    have hj : 2*(J:ℝ)+1 < 2*m := by exact_mod_cast hJ
    linarith only [hj]
  have hx : 0 ≤ excess v := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h.low i))
  have hb := h.max_degree hd
  rw [he,h.excess_eq,shortBound]
  refine (far_pairs v (T ×ˢ T) D J h.low (fun _ _ => ⟨hb _,hb _⟩) hJ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [card_product,sq,Nat.cast_mul]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr ht)

end Branch

open Branch

theorem close_bound (B D J n : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    prob w (fun S =>
      32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S ∧ ¬ hubs (D+1) 1 S ∧
      2*J+1 < 2*coreSize S+coreSurplus S ∧
      shortBound B D J (2*(coreSize S:ℝ)+coreSurplus S)
        ((coreCost S:ℝ)-coreSurplus S) ≤ p ∧ close B J S) ≤ 16*p := by
  refine event_probability hp w hw hw₁ hc (fun _ h => ⟨h.1,h.2.1⟩) ?_
  rintro A m v S ⟨_,_,hd,hJ,hp',_⟩ hrec
  obtain ⟨T,ht,hT⟩ := small_tails v B
  refine (avg_mono ?_).trans ((tail_estimate hrec hd hJ ht).trans hp')
  intro π
  apply bit_mono
  rintro ⟨hv,U,ha,he,_,_,_,_,_,hu⟩
  have hr : Realizes A (within A U) (v ∘ π.symm) := he.symm ▸ read_realizes hv.1
  exact close_pair hT ha hr hv hu

end

end CliqueSubdivisions.Bare
