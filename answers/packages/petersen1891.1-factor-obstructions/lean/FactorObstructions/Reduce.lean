module

public import FactorObstructions.Slack

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

noncomputable def reduce (x : E → ℝ) (M : Finset E) (r : ℝ) (e : E) :=
  (x e - r * mark M e) / (1-r)

variable {r : ℝ}

omit [Fintype V] [Fintype E] in
lemma sum_reduce (N : Finset E) :
    (∑ e ∈ N, reduce x M r e) = ((∑ e ∈ N, x e) - r * ∑ e ∈ N, mark M e) / (1-r) := by
  simp only [reduce,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum]

omit [Fintype V] in
lemma weight_reduce :
    weight w (reduce x M r) = (weight w x - r * ∑ e ∈ M, w e) / (1-r) := by
  rw [← mark_weight]
  simp only [weight,reduce,div_eq_mul_inv,sum_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

namespace Step

variable (st : G.Step M x r)
include st

lemma coordinate (he : e ∈ M) : r ≤ x e :=
  st.min _ (mem_stepSet.mpr (.inl ⟨e,he,rfl⟩))

lemma odd_bound (h : G.Fractional x) (ho : Odd S.card) :
    1 ≤ ∑ e ∈ G.cut S, reduce x M r e := by
  rw [sum_reduce, le_div_iff₀ (sub_pos.mpr st.small)]
  by_cases hm : 1 < ∑ e ∈ G.cut S, mark M e
  · have hmin := st.min _ (mem_stepSet.mpr (.inr ⟨S,⟨ho,hm⟩,rfl⟩))
    have := (le_div_iff₀ (sub_pos.mpr hm)).mp hmin
    linarith
  have := mul_le_mul_of_nonneg_left (le_of_not_gt hm) st.positive.le
  linarith [h.oddCut S ho]

lemma positive_support {a : E} (ha : 0 < reduce x M r a) : 0 < x a := by
  have h : 0 < x a - r * mark M a := by
    unfold reduce at ha
    have := (lt_div_iff₀ (sub_pos.mpr st.small)).mp ha
    simpa using this
  have hn : 0 ≤ mark M a := by unfold mark; split <;> simp
  linarith [mul_nonneg st.positive.le hn]

lemma fractional (m : G.Matching x M) (h : G.Fractional x) :
    G.Fractional (reduce x M r) := by
  refine ⟨?_, fun e he => h.clean e (st.positive_support he), ?_,
    fun _ ho => st.odd_bound h ho⟩
  · intro e
    apply div_nonneg _ (sub_nonneg.mpr st.small.le)
    by_cases he : e ∈ M
    · simpa [mark,he] using sub_nonneg.mpr (st.coordinate he)
    simpa [mark,he] using h.nonneg e
  intro v
  rw [sum_reduce,h.degree,m.mark_degree,mul_one,div_self (sub_pos.mpr st.small).ne']

lemma improve (hl : ∑ e ∈ M, w e < weight w x) :
    weight w x ≤ weight w (reduce x M r) := by
  rw [weight_reduce,le_div_iff₀ (sub_pos.mpr st.small)]
  linarith [mul_lt_mul_of_pos_left hl st.positive]

lemma subset : pos (reduce x M r) ⊆ pos x :=
  fun _ he => mem_pos.mpr (st.positive_support (mem_pos.mp he))

lemma progress (m : G.Matching x M) :
    (pos (reduce x M r)).card < (pos x).card ∨ G.Tight (reduce x M r) := by
  rcases mem_stepSet.mp st.critical with ⟨e,he,hx⟩|⟨S,⟨ho,hl⟩,ht⟩
  · left
    apply card_lt_card
    apply (ssubset_iff_of_subset st.subset).mpr
    refine ⟨e,mem_pos.mpr (m.positive e he),?_⟩
    simp [mem_pos,reduce,mark,hx,he]
  right
  refine ⟨S,m.active ho hl,?_⟩
  rw [sum_reduce,div_eq_iff (sub_pos.mpr st.small).ne']
  have h := (div_eq_iff (sub_pos.mpr hl).ne').mp ht
  linarith

end Step

end FactorObstructions.Graph
