module

public import MatchingRatio.Side

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- The weighted near-perfect to perfect ratio. -/
noncomputable def near (G : Edges V) (b : Finset V → ℝ) :=
  (∑ M ∈ ensemble G with #(missed M) = 2, mass b M) / Z G b ∅

omit [DecidableEq V] in
theorem Pairs.size (g : Pairs G) : #G ≤ Fintype.card V ^ 2 := by
  classical
  let T := (univ : Finset (V × V)).image (fun p => ({p.1,p.2} : Finset V))
  have sub : G ⊆ T := by
    intro e he
    obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp (g e he)
    exact mem_image.mpr ⟨(v,w),mem_univ _,rfl⟩
  have a := (card_le_card sub).trans card_image_le
  simpa [Fintype.card_prod,sq] using a

theorem state_iff (A : Finset V) :
    states G A = (ensemble G).filter (fun M => missed M = A) := by
  ext M
  rw [mem_states,mem_filter]
  simp [Finset.ext_iff,mem_missed]

theorem Model.sum_pairs (h : Model G b K) (D : Finset (V × V))
    (cover : ∀ M ∈ ensemble G, #(missed M) = 2 → ∃ p ∈ D, missed M = {p.1,p.2}) :
    near G b ≤ ∑ p ∈ D, C G b p.1 p.2 := by
  rw [near,sum_div]
  let U := (ensemble G).filter (fun M => #(missed M) = 2)
  have step := finite_budget (A := U) (f := wt G b)
    (I := D) (Q := fun p M => missed M = ({p.1,p.2} : Finset V))
    (fun _ u => h.wt_nn (mem_filter.mp u).1)
    (fun M u => cover M (mem_filter.mp u).1 (mem_filter.mp u).2)
  refine step.trans (sum_le_sum ?_)
  intro p _
  unfold C ratio
  rw [state_iff]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ u _ => h.wt_nn (mem_filter.mp u).1)
  intro M m
  obtain ⟨m',a⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨(mem_filter.mp m').1,a⟩

theorem Model.ratio_bound (h : Model G b K) :
    near G b ≤ (Fintype.card V : ℝ)^2 * scale G K ^ Linear.degree #(levels G b) := by
  refine (h.sum_pairs univ ?_).trans ?_
  · intro M _ two
    obtain ⟨v,w,_,eq⟩ := card_eq_two.mp two
    exact ⟨(v,w),mem_univ _,eq⟩
  apply le_trans (b := ∑ _ : V × V, scale G K ^ Linear.degree #(levels G b))
  · exact sum_le_sum fun _ _ => h.pair_bound _ _
  simp [Fintype.card_prod,sq]

theorem Model.band_bound {I : Type*} [Fintype I] {idx : V → I} {w : I → ℝ} {L : ℝ}
    (h : Model G b K) (o : Bands G b idx w L) :
    near G b ≤ (Fintype.card V : ℝ)^2 * (scale G K * L^2) ^ Linear.degree (Fintype.card I) := by
  refine (h.sum_pairs univ ?_).trans ?_
  · intro M _ two
    obtain ⟨v,w,_,eq⟩ := card_eq_two.mp two
    exact ⟨(v,w),mem_univ _,eq⟩
  apply le_trans (b := ∑ _ : V × V, (scale G K * L^2) ^ Linear.degree (Fintype.card I))
  · exact sum_le_sum fun _ _ => h.band_pair o _ _
  simp [Fintype.card_prod,sq]

theorem Split.flip (s : Split G H) : Split G Hᶜ := by
  intro x y e
  simp only [mem_compl,not_not,s x y e]

theorem Model.bipartite (h : Model G b K) (s : Split G H) :
    near G b ≤ (#H : ℝ) * #Hᶜ * (2 * sideScale G K ^ (#(sideLevels G b H) - 1)) := by
  refine (h.sum_pairs (H ×ˢ Hᶜ) ?_).trans ?_
  · intro M m two
    obtain ⟨v,w,_,eq⟩ := card_eq_two.mp two
    have a : M ∈ states G {v,w} := by rw [state_iff]; exact mem_filter.mpr ⟨m,eq⟩
    by_cases hv : v ∈ H <;> by_cases hw : w ∈ H
    · rw [h.none_same s hv hw] at a
      simp at a
    · exact ⟨(v,w),mem_product.mpr ⟨hv,mem_compl.mpr hw⟩,eq⟩
    · exact ⟨(w,v),mem_product.mpr ⟨hw,mem_compl.mpr hv⟩,eq.trans (pair_comm _ _)⟩
    rw [h.none_same s.flip (mem_compl.mpr hv) (mem_compl.mpr hw)] at a
    simp at a
  apply le_trans (b := ∑ _ ∈ H ×ˢ Hᶜ, 2 * sideScale G K ^ (#(sideLevels G b H) - 1))
  · exact sum_le_sum fun p w =>
      (C_le G b p.1 p.2).trans (h.side_bound s (mem_product.mp w).1)
  simp

end MatchingRatio
