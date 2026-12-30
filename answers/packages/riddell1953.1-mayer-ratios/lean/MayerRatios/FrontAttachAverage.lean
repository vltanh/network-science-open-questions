module

public import MayerRatios.FrontAttachSurvive

@[expose] public section

namespace MayerRatios.Front.Attachment

open Finset Nbc
open scoped Classical
noncomputable section

variable {V : Type}

lemma split_product (w : Sym2 (Option V) → ℝ) (G : Finset (Sym2 V)) (S : Finset V) :
    (∏ e ∈ enlarge G S, w e) = (∏ e ∈ G, w (free V e)) * ∏ j ∈ S, w (spoke V j) := by
  rw [enlarge,prod_union (disjoint _ _),prod_map,prod_map]

variable [Fintype V]

/-- The trials of edges at the new vertex are independent of the internal trials. -/
lemma split_prob (w : Sym2 (Option V) → ℝ) (G : Finset (Sym2 V)) (S : Finset V) :
    probability w (allEdges (Option V)) (enlarge G S) =
      probability (w ∘ free V) (allEdges V) G * probability (w ∘ spoke V) univ S := by
  rw [probability,enlarge_all,enlarge_diff,split_product,split_product]
  simp only [probability,Function.comp_apply]
  ring

lemma mean_degree (w : V → ℝ) :
    (∑ j, w j) = ∑ S ∈ univ.powerset, probability w univ S * #S := by
  have h := average (E := univ) w univ (fun j => {j}) (fun _ => 1)
    (fun _ _ => subset_univ _)
  have he (S : Finset V) : (univ.filter fun j => ({j} : Finset V) ⊆ S) = S := by
    ext j
    simp
  simpa only [prod_singleton,one_mul,he,sum_const,nsmul_eq_mul,mul_one] using h

/-- The expected number of surviving spanning trees for the chosen order and edge weights. -/
def expected (c : V → ℝ) (w : Sym2 V → ℝ) :=
  ∑ H ∈ (allEdges V).powerset, probability w (allEdges V) H * #(survivors c H)

lemma expected_option (c : Option V → ℝ) (w : Sym2 (Option V) → ℝ) :
    expected c w = ∑ H ∈ (allEdges (Option V)).powerset,
      probability w (allEdges (Option V)) H * #(survivors c H) := by
  refine sum_congr rfl fun H _ => ?_
  congr 2

lemma local_bound {c : V → ℝ} (hn : ∀ i, c i < 0) {w : Sym2 (Option V) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hu : ∀ e, w e ≤ 1) (G : Finset (Sym2 V)) (S : Finset V) :
    probability (w ∘ free V) (allEdges V) G * #(survivors c G) *
      (probability (w ∘ spoke V) univ S * #S) ≤
      probability w (allEdges (Option V)) (enlarge G S) *
        #(survivors (raise c) (enlarge G S)) := by
  rw [mul_mul_mul_comm,← split_prob,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_leaf hn G S))
    (probability_nonneg hw hu _ _)

lemma add_vertex {c : V → ℝ} (hn : ∀ i, c i < 0) {w : Sym2 (Option V) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hu : ∀ e, w e ≤ 1) :
    expected c (w ∘ free V) * (∑ j, w (spoke V j)) ≤ expected (raise c) w := by
  rw [expected,expected_option,mean_degree (fun j => w (spoke V j)),sum_mul_sum,← sum_product']
  refine sum_le_sum_of_injOn
    (fun p : Finset (Sym2 V) × Finset V => enlarge p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _ q _ he
    obtain ⟨h,k⟩ := enlarge_inj he
    exact Prod.ext h k
  · refine image_subset_iff.mpr fun p hp => mem_powerset.mpr ?_
    rw [enlarge_all]
    exact enlarge_mono (mem_powerset.mp (mem_product.mp hp).1) (subset_univ _)
  · intro p _
    exact local_bound hn hw hu p.1 p.2
  intro H _ _
  exact mul_nonneg (probability_nonneg hw hu _ H) (Nat.cast_nonneg _)

end
end MayerRatios.Front.Attachment
