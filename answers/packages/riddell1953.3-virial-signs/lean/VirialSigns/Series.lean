module

public import VirialSigns.Mayer
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Partial renewal sums and convergence on the closed positive axis. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

open Filter Topology

variable {u w : ℕ → ℝ}

private theorem renewal_partial
    (h₀ : u 0 = 1)
    (h : ∀ n : ℕ, u (n+1) = ∑ i ∈ range (n+1), w i*u (n-i))
    (n : ℕ) :
    ∑ j ∈ range (n+1), u j = 1 + ∑ i ∈ range n, w i * ∑ j ∈ range (n-i), u j := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [sum_range_succ,ih,h,add_assoc]
    congr 1
    rw [sum_range_succ (n := n) (f := fun i => w i*u (n-i)),
      ← add_assoc, ← sum_add_distrib, sum_range_succ (n := n)]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [← mul_add,show n+1-i = n-i+1 by omega,sum_range_succ]
    · simp

private theorem renewal_summable
    (h₀ : u 0 = 1)
    (h : ∀ n : ℕ, u (n+1) = ∑ i ∈ range (n+1), w i*u (n-i))
    (hu : ∀ j, 0 ≤ u j) (hw : ∀ i, 0 ≤ w i) :
    Summable u ↔ ∃ s : ℝ, s < 1 ∧ ∀ k, ∑ i ∈ range k, w i ≤ s := by
  have hm : Monotone (fun n => ∑ j ∈ range n, u j) :=
    fun _ _ hmn => sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun i _ _ => hu i)
  constructor
  · intro hs
    have hp := hs.tsum_pos hu 0 (by rw [h₀]; norm_num)
    refine ⟨((∑' j, u j)-1)/(∑' j, u j), (div_lt_iff₀ hp).mpr (by linarith), ?_⟩
    intro k
    rw [le_div_iff₀ hp]
    have hd := hs.hasSum.tendsto_sum_nat.const_mul (∑ i ∈ range k, w i)
    apply le_of_tendsto hd
    refine Eventually.of_forall fun n => ?_
    rw [le_sub_iff_add_le',sum_mul]
    calc
      _ ≤ 1 + ∑ i ∈ range k, w i * ∑ j ∈ range (n+k-i), u j := by
        apply add_le_add_right
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (hm (show n ≤ n+k-i by omega)) (hw i)
      _ ≤ 1 + ∑ i ∈ range (n+k), w i * ∑ j ∈ range (n+k-i), u j :=
        add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun i _ _ => mul_nonneg (hw i) (sum_nonneg (fun j _ => hu j)))) _
      _ ≤ ∑' j, u j := by
        rw [← renewal_partial h₀ h]
        exact hs.sum_le_tsum _ (fun j _ => hu j)
  · rintro ⟨s,hs,hb⟩
    have hp := sub_pos.mpr hs
    apply summable_of_sum_range_le hu (c := 1/(1-s))
    intro n
    cases n with
    | zero => simpa using (show 0 ≤ 1/(1-s) by positivity)
    | succ n =>
      have hi : ∑ j ∈ range (n+1), u j ≤ 1+s*∑ j ∈ range (n+1), u j := by
        calc
          _ = _ := renewal_partial h₀ h n
          _ ≤ 1 + ∑ i ∈ range n, w i * ∑ j ∈ range (n+1), u j :=
            add_le_add_right (sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hm (show n-i ≤ n+1 by omega)) (hw i))) _
          _ ≤ _ := by
            rw [← sum_mul]
            exact add_le_add_right (mul_le_mul_of_nonneg_right (hb n) (sum_nonneg (fun j _ => hu j))) _
      rw [le_div_iff₀ hp]
      linarith

/-- At a nonnegative argument, even at the radius, the renewal series
converges exactly when the partial sums of factors stay uniformly below one. -/
theorem renewal_iff (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun j => u j*x^j) ↔
      ∃ s : ℝ, s < 1 ∧ ∀ k, ∑ i ∈ range k, w (i+1)*x^(i+1) ≤ s := by
  apply renewal_summable (w := fun i => w (i+1)*x^(i+1)) (by simp [hr.1]) _
    (fun j => mul_nonneg (renewal_nonneg hr hw j) (by positivity))
    (fun i => mul_nonneg (hw i) (by positivity))
  intro n
  rw [hr.2,sum_mul]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1 = i+1+(n-i) by omega,pow_add]
  ring

end

end VirialSigns
