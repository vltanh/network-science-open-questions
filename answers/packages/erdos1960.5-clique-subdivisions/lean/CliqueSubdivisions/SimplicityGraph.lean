module

public import CliqueSubdivisions.SimplicityCore

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def graphLaw (S : EdgeSet n) := simpleLaw (coreSize S) (size S) (coreSurplus S)
def degreeLaw (S : EdgeSet n) := completeMass (coreSize S) (coreSurplus S) (coreSurplus S)

private lemma realization_total (S : EdgeSet n) :
    simpleTotal (coreSize S) (size S) (coreSurplus S) =
      ((size S).factorial : ℝ) * 2^(size S) * (bucket S).card := by
  rw [words_total (profile_eq S), bucket_total]
  exact total_words (verts S) (size S)

lemma realization_pos (S : EdgeSet n) :
    0 < simpleTotal (coreSize S) (size S) (coreSurplus S) := by
  rw [realization_total]
  exact mul_pos (by positivity) (bucket_pos S)

lemma graphLaw_sum (S : EdgeSet n) : HasSum (graphLaw S) 1 :=
  simpleLaw_sum (realization_pos S)

lemma graphLaw_eq (S : EdgeSet n) (y : ℕ → ℕ) :
    graphLaw S y = (∑ T ∈ bucket S, bit (coreCounts T = y)) / (bucket S).card := by
  have he : simplePart (coreSize S) (size S) (coreSurplus S) y =
      ((size S).factorial : ℝ) * 2^(size S) * (∑ T ∈ bucket S, bit (coreCounts T = y)) := by
    rw [word_sum (profile_eq S)]
    have h := list_sum (verts S) (size S) (fun z => bit (z = y))
    rw [← bucket_sum S (fun z => bit (z = y))] at h
    exact h
  rw [graphLaw,simpleLaw,he,realization_total,mul_div_mul_left _ _ (by positivity)]

private lemma degree_pos (S : EdgeSet n) :
    0 < weight (coreSize S) (coreSurplus S) (coreSurplus S) := by
  obtain ⟨w,_,hw⟩ := legal_has_word (within_legal S)
  obtain ⟨x,hx,_⟩ := list_of_word (profile_eq S) hw.2
  rw [← sum_term]
  apply sum_pos' (fun _ _ => term_nonneg _ _)
  exact ⟨x,mem_univ _,by rw [term,ite_eq_left hx]; exact product_pos _⟩

lemma degree_nonneg (S : EdgeSet n) (y : ℕ → ℕ) : 0 ≤ degreeLaw S y := by
  apply div_nonneg _ (degree_pos S).le
  apply sum_nonneg
  intro x _
  split
  · exact (product_pos x).le
  exact le_rfl

lemma degreeLaw_sum (S : EdgeSet n) : HasSum (degreeLaw S) 1 := by
  let s := coreSize S
  let u := coreSurplus S
  have h : HasSum (fun y => ∑ x : ListX s u, if total x = u ∧ histogram x = y then
      product x else 0) (weight s u u) := by
    rw [← sum_term]
    apply hasSum_sum
    intro x _
    by_cases hx : total x = u
    · simpa only [hx,ite_true,true_and,term] using hasSum_ite_eq' (histogram x) (product x)
    simp [term,hx]
  have hh := h.div_const (weight s u u)
  rw [div_self (degree_pos S).ne'] at hh
  exact hh

lemma graph_variation (S : EdgeSet n) :
    variation (graphLaw S) (degreeLaw S) ≤ simplicityCost (coreSize S) (coreSurplus S) := by
  by_cases h : 32 ≤ coreSize S ∧ 2 * coreSurplus S ≤ coreSize S
  · exact comparison h.1 h.2 (profile_eq S) (realization_pos S)
  rw [simplicityCost,ite_eq_right h]
  exact variation_unit (graphLaw_sum S) (degreeLaw_sum S)
    (simple_nonneg (realization_pos S)) (degree_nonneg S)

private lemma average (w : EdgeSet n → ℝ) (hc : ∀ S T, S.card = T.card → w S = w T)
    (f : EdgeSet n → ℝ) :
    ∑ S, w S * ((∑ T ∈ bucket S, f T) / (bucket S).card) = ∑ S, w S * f S := by
  have hf (U : Finset (EdgeSet n)) : (univ.filter fun T => T ∈ U) = U := by ext; simp
  calc
    _ = ∑ S, ∑ T, if S ∈ bucket T then w S * f T / (bucket S).card else 0 := by
      apply sum_congr rfl
      intro S _
      have he : ∀ T, S ∈ bucket T ↔ T ∈ bucket S := fun T => by
        rw [bucket_mem,bucket_mem,eq_comm]
      simp only [he, ← sum_filter, hf, div_eq_mul_inv, ← sum_mul, ← mul_sum, mul_assoc]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      rw [← sum_filter, hf, sum_eq_card_nsmul (b := w T * f T / (bucket T).card), nsmul_eq_mul,
        mul_div_cancel₀ _ (bucket_pos T).ne']
      intro S hs
      rw [hc S T (bucket_size hs),bucket_eq hs]

lemma graph_mass (w : EdgeSet n → ℝ) (hc : ∀ S T, S.card = T.card → w S = w T) :
    graphMass w = fun y => ∑ S, w S * graphLaw S y := by
  funext y
  simp_rw [graphLaw_eq]
  rw [average w hc (fun T => bit (coreCounts T = y))]
  unfold graphMass prob
  apply sum_congr rfl
  intro S _
  by_cases h : coreCounts S = y <;> simp [h,bit]

private lemma variation_sum {I X : Type} [Fintype I] {w : I → ℝ} {p q : I → X → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, HasSum (p i) 1) (hq : ∀ i, HasSum (q i) 1) :
    variation (fun y => ∑ i, w i * p i y) (fun y => ∑ i, w i * q i y) ≤
      ∑ i, w i * variation (p i) (q i) := by
  have hsum {g : I → X → ℝ} (hg : ∀ i, HasSum (g i) 1) :
      HasSum (fun y => ∑ i, w i * g i y) (∑ i, w i * 1) :=
    hasSum_sum fun i _ => (hg i).mul_left _
  have h₁ : HasSum (fun y => ∑ i, w i * |p i y - q i y|)
      ((∑ i, w i * variation (p i) (q i)) * 2) := by
    rw [sum_mul]
    apply hasSum_sum
    intro i _
    rw [mul_assoc,variation,div_mul_cancel₀ _ (by norm_num)]
    exact ((hp i).sub (hq i)).summable.abs.hasSum.mul_left _
  rw [variation,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply hasSum_le _ ((hsum hp).sub (hsum hq)).summable.abs.hasSum h₁
  intro y
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]

lemma aggregate {w : EdgeSet n → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    variation (graphMass w) (coefficientMixture w) ≤
      ∑ S, w S * simplicityCost (coreSize S) (coreSurplus S) := by
  rw [graph_mass w hc]
  exact (variation_sum hw graphLaw_sum degreeLaw_sum).trans
    (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (graph_variation S) (hw S))

end

end CliqueSubdivisions.Simplicity
