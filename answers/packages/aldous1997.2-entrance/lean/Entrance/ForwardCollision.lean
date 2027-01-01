module

public import Entrance.ForwardBins

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {n k : ℕ} {T : ℝ} {z a : Fin n → ℝ}

private lemma entry_nonneg (hz : ∀ i, 0 < z i) (a : Fin n → ℝ) (T : ℝ) (j : Fin k) (i : Fin n) :
    0 ≤ entry z a T k j i := by
  unfold entry
  split
  · exact (hz _).le
  · exact le_rfl

private lemma assigned_square (z : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hT : 0 < T) (hk : 0 < k) :
    ∑ j, ∑ i, (entry z a T k j i)^2 = (∑ i, z i^2) - missed z a T := by
  rw [sum_comm,missed,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : T < a i
  · rw [ite_eq_left hi,sub_self]
    refine sum_eq_zero fun j _ => ?_
    have h : ¬inBin T k j (a i) := fun he => (not_le.mpr hi) (he.2.trans (levels_le hT j))
    simp [entry,h]
  obtain ⟨j,hj⟩ := inBin_exists hk (ha i) (le_of_not_gt hi)
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [entry,hi,hj]
  intro u _ hu
  have he : ¬inBin T k u (a i) := fun h => hu (inBin_unique hT h hj)
  simp [entry,he]

private lemma bin_square (z a : Fin n → ℝ) (T : ℝ) (j : Fin k) :
    (binValue z a T k j)^2 = (∑ i, (entry z a T k j i)^2) +
      ∑ i, ∑ l, if i ≠ l ∧ inBin T k j (a i) ∧ inBin T k j (a l) then z i*z l else 0 := by
  rw [binValue,sq,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (l : Fin n) : (if i ≠ l ∧ inBin T k j (a i) ∧ inBin T k j (a l)
      then z i*z l else 0) =
      if i ≠ l then entry z a T k j i * entry z a T k j l else 0 := by
    by_cases hi : inBin T k j (a i) <;> by_cases hl : inBin T k j (a l) <;>
      simp [entry,hi,hl]
  simp_rw [he]
  rw [mul_sum,sq,← sum_filter,filter_ne]
  exact (add_sum_erase univ (fun l => entry z a T k j i * entry z a T k j l)
    (mem_univ i)).symm

lemma sample_square (z : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hT : 0 < T) (hk : 0 < k) :
    ∑ j, (binValue z a T k j)^2 = (∑ i, z i^2) - missed z a T + collisions z a T k := by
  simp only [bin_square,sum_add_distrib,assigned_square z ha hT hk,collisions]

private def peak (z a : Fin n → ℝ) (T : ℝ) (k : ℕ) (j : Fin k) :=
  (insert 0 (univ.image (entry z a T k j))).max' (insert_nonempty _ _)

private lemma le_peak (z a : Fin n → ℝ) (T : ℝ) (j : Fin k) (i : Fin n) :
    entry z a T k j i ≤ peak z a T k j :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

private lemma peak_witness {j : Fin k} (h : 0 < peak z a T k j) :
    ∃ i, inBin T k j (a i) ∧ z i = peak z a T k j := by
  have he : peak z a T k j ∈ insert 0 (univ.image (entry z a T k j)) := max'_mem _ _
  obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_insert.mp he).resolve_left h.ne')
  unfold entry at hi
  split at hi
  · next h' => exact ⟨i,h',hi⟩
  · exact absurd hi h.ne

private lemma rank_peak (hz : ∀ i, 0 < z i) (hT : 0 < T) (a : Fin n → ℝ) (k i : ℕ) :
    ranked (peak z a T k) i ≤ ranked z i := by
  by_contra! hh
  have hn := rank_nonneg z (fun j => (hz j).le) i
  obtain ⟨e,he,h⟩ := (ranked_above _ i _ hn).mp hh
  choose g hg hg' using (fun j => peak_witness (hn.trans_lt (h j)))
  have hgi : Function.Injective g := by
    intro j l hjl
    exact he (inBin_unique hT (hg j) (by rw [hjl]; exact hg l))
  exact lt_irrefl _ ((ranked_above z i _ hn).mpr ⟨g,hgi,fun j => (h j).trans_eq (hg' j).symm⟩)

private lemma peak_product (hz : ∀ i, 0 < z i) (a : Fin n → ℝ) (T : ℝ) (j : Fin k) :
    ∑ i, (entry z a T k j i)^2 ≤ peak z a T k j * binValue z a T k j := by
  rw [binValue,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_peak z a T j i) (entry_nonneg hz a T j i)

lemma rank_product (hz : ∀ i, 0 < z i) (ha : ∀ i, 0 < a i) (hT : 0 < T) (hk : 0 < k) :
    (∑ i, z i^2) - missed z a T ≤
      ∑ i ∈ range (n+k), ranked z i * ranked (binValue z a T k) i := by
  let w := binValue z a T k
  have hw (j) : 0 ≤ w j := sum_nonneg fun i _ => entry_nonneg hz a T j i
  rw [← assigned_square z ha hT hk]
  calc
    _ ≤ ∑ j, peak z a T k j * w j := sum_le_sum fun j _ => peak_product hz a T j
    _ ≤ ∑ i ∈ range k, ranked (peak z a T k) i * ranked w i := rank_rearrange _ _
    _ ≤ ∑ i ∈ range k, ranked z i * ranked w i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (rank_peak hz hT a k i) (rank_nonneg w hw i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left k n))
      (fun i _ _ => mul_nonneg (rank_nonneg z (fun i => (hz i).le) i) (rank_nonneg w hw i))

lemma collision_nonneg (hz : ∀ i, 0 < z i) (a : Fin n → ℝ) (T : ℝ) (k : ℕ) :
    0 ≤ collisions z a T k := by
  refine sum_nonneg fun _ _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact (mul_pos (hz i) (hz j)).le
  exact le_rfl

/-- The squared error of sorting is at most the missed squares plus ordered collisions. See `lem:sorting`. -/
lemma sort_cost_strong (hz : ∀ i, 0 < z i) (ha : ∀ i, 0 < a i) (hT : 0 < T) (hk : 0 < k) :
    dist (sorted z) (sample T k (work z a)) ^ 2 ≤ missed z a T + collisions z a T k := by
  rw [sample_work z a ha hT,dist_ranked _ _ (Nat.le_add_right n k) (Nat.le_add_left k n),
    sample_square z ha hT hk]
  linarith only [rank_product hz ha hT hk]

end Forward

end Entrance
