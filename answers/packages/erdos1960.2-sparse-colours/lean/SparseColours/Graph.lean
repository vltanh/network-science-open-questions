module

public import SparseColours.Colours

/-! Graph specialisation of the deletion inequality and independent test durations. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

theorem graph_deletion (n : 2 ≤ Fintype.card V) (r T : ℕ) (x : Multiset (Pair V)) :
    ∑ t ∈ Finset.range (T+1), starLoss incident (stage q r) (feasible q r) t x ≤
      ((1 + 2 / (Fintype.card V : ℝ))^T - 1) *
        ∑ t ∈ Finset.range (T+1), draws (activity q r) (t+1) x :=
  star_deletion incident (stage q r) (feasible q r) (by positivity)
    (stage_mono q r) (feasible_nonneg q r) (feasible_anti q r)
    (stage_nonneg q r) (pair_hit_vertex n) pair_hit_edge T x

theorem fatal_both {x : Multiset (Pair V)} {e : Pair V} (h : fatal q x e) :
    e.val.1 ∈ active q x ∧ e.val.2 ∈ active q x := by
  constructor <;> apply Finset.mem_filter.mpr <;>
    exact ⟨Finset.mem_univ _, e, by simp [incident], h⟩

theorem charged_nonneg (r : ℕ) (x : Multiset (Pair V)) (e : Pair V) :
    0 ≤ charged q r x e := by
  unfold charged
  split_ifs <;> norm_num

theorem charged_le_one (r : ℕ) (x : Multiset (Pair V)) (e : Pair V) :
    charged q r x e ≤ 1 := by
  unfold charged
  split_ifs <;> norm_num

theorem charged_bound (n : 2 ≤ Fintype.card V) (r : ℕ) (x : Multiset (Pair V)) :
    avg (charged q r x) ≤ (activity q r x)^2 := by
  rw [active_at]
  by_cases h : opt q x = r
  · rw [ite_eq_left h]
    refine le_trans (avg_le ?_) (both_endpoints n (active q x))
    intro e
    unfold charged
    split
    · rename_i h'
      rw [ite_eq_left (fatal_both q h'.2)]
    · split <;> norm_num
  · unfold charged
    simp [h]

theorem activity_nonneg (r : ℕ) (x : Multiset (Pair V)) : 0 ≤ activity q r x :=
  mul_nonneg (stage_nonneg q r x) (feasible_nonneg q r x)

theorem charged_product (n : 2 ≤ Fintype.card V) (r : ℕ) (x y : Multiset (Pair V)) :
    avg (fun e => charged q r x e * charged q r y e) ≤ activity q r x * activity q r y := by
  rcases le_total (activity q r x) (activity q r y) with h | h
  · refine le_trans (avg_le fun e => mul_le_of_le_one_right
      (charged_nonneg q r x e) (charged_le_one q r y e)) ?_
    refine (charged_bound q n r x).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left h (activity_nonneg q r x)
  · refine le_trans (avg_le fun e => mul_le_of_le_one_left
      (charged_nonneg q r y e) (charged_le_one q r x e)) ?_
    refine (charged_bound q n r y).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right h (activity_nonneg q r y)

theorem test_duration {ι : Type*} (n : 2 ≤ Fintype.card V)
    (r : ℕ) (x : ι → Multiset (Pair V)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) :
    avg (fun e => (∑ i ∈ s, w i * charged q r (x i) e)^2) ≤
      (∑ i ∈ s, w i * activity q r (x i))^2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [avg_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [avg_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_mul_mul_comm (w i) _ (w j)]
  rw [mul_avg]
  exact mul_le_mul_of_nonneg_left (charged_product q n r (x i) (x j)) (mul_nonneg (hw i) (hw j))

end

end SparseColours
