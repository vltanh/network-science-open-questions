module

public import BalancedExchange.Middle

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [Fintype B]

theorem factorial_nonneg (z : ℤ) : 0 ≤ (z : ℝ) * ((z : ℝ) - 1) := by
  exact_mod_cast (show 0 ≤ z * (z-1) by simpa [excess] using excess_nonneg z 0)

theorem mid_sum [Nonempty B] (x : B → ℤ) :
    ∃ m : ℤ, 2 * (∑ i, excess (x i) m) ≤ ∑ i, ∑ j, pairCost (x i) (x j) := by
  classical
  obtain ⟨l, hl, low⟩ := univ.exists_min_image x univ_nonempty
  obtain ⟨h, hh, high⟩ := univ.exists_max_image x univ_nonempty
  by_cases ne : l = h
  · subst h
    have eq (i : B) := le_antisymm (high i (mem_univ _)) (low i (mem_univ _))
    exact ⟨x l, by simp only [eq, excess, sub_self, zero_mul, sum_const_zero, mul_zero]
                   exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => pairCost_nn ..))⟩
  let m := (x l + x h)/2
  let f (i j : B) := pairCost (x i) (x j)
  have fs (i j : B) : f i j = f j i := pairCost_comm _ _
  have end_eq : excess (x l) m + excess (x h) m = f l h := ends _ _
  have diag (i : B) : f i i = 0 := by simp [f, pairCost]
  have row (i : B) (hi : i ∈ univ) :
      excess (x i) m + ((if i = l then excess (x h) m else 0) +
        (if i = h then excess (x l) m else 0)) ≤ f i l + f i h := by
    by_cases a : i = l
    · subst i
      simp only [ite_true, ite_eq_right ne, diag]
      omega
    by_cases b : i = h
    · subst i
      simp only [ite_true, ite_eq_right (Ne.symm ne), diag, fs h l]
      omega
    rw [ite_eq_right a, ite_eq_right b, zero_add, add_zero]
    exact mid_pair (low _ hi) (high _ hi)
  have col (i : B) (_ : i ∈ univ) :
      f i l + f i h + ((if i = l then (∑ j, f j l) - f l h else 0) +
        (if i = h then (∑ j, f j h) - f l h else 0)) ≤ ∑ j, f i j := by
    by_cases a : i = l
    · subst i
      simp only [ite_true, ite_eq_right ne, diag, fs l]
      rw [fs h l]
      omega
    by_cases b : i = h
    · subst i
      simp only [ite_true, ite_eq_right (Ne.symm ne), diag, fs h]
      omega
    rw [ite_eq_right a, ite_eq_right b, zero_add, add_zero, ← sum_pair ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pairCost_nn ..)
  have a := sum_le_sum row
  have b := sum_le_sum col
  simp only [sum_add_distrib, sum_ite_eq', ite_eq_left hl, ite_eq_left hh] at a b
  exact ⟨m, by change 2 * _ ≤ ∑ i, ∑ j, f i j; omega⟩

/-- A cluster's possible saving is at most the sum of the best
    two-count savings over unordered pairs. See `lem:occupancy`. -/
theorem occupancy [Nonempty B] (x y : B → ℤ) (same : (∑ i, x i) = ∑ i, y i) :
    2 * ((∑ i, (x i)^2) - ∑ i, (y i)^2) ≤ ∑ i, ∑ j, pairCost (x i) (x j) := by
  obtain ⟨m, total⟩ := mid_sum x
  have le (i : B) (_ : i ∈ univ) :
      (x i)^2 - (y i)^2 ≤ excess (x i) m + (2*m+1)*(x i-y i) := by
    have base := excess_nonneg (y i) m
    unfold excess at *
    linarith
  have sum := sum_le_sum le
  rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib, same] at sum
  omega

end BalancedExchange
