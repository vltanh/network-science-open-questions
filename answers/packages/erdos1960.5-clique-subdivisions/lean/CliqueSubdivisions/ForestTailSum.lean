module

public import CliqueSubdivisions.ForestScale

/-! Sum an exponential bound around a real center over the integer lattice. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {d M : ℝ}

lemma exp_tail (hd : 1 ≤ d) (n : ℕ) :
    (∑ j ∈ range n, exp (-(j:ℝ)/d)) ≤ 2*d := by
  have hd' := zero_lt_one.trans_le hd
  let f (j : ℕ) := exp (-(j:ℝ)/d)
  have hh : exp (-(1/d)) ≤ d/(1+d) := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (1/d)) hd'.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ hd'.ne'] at he
    linarith only [he]
  have he : (1+d)*exp (-(1/d)) ≤ d := by
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp hh)
  calc
    _ ≤ ∑ j ∈ range n, (1+d)*(f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      have h : f (j+1) = f j * exp (-(1/d)) := by
        unfold f
        rw [← exp_add]
        push_cast
        ring_nf
      rw [h]
      change f j ≤ _
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ f j from (exp_pos _).le)]
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub',show f 0 = 1 by simp [f]]
      linarith only [hd,mul_nonneg (show 0 ≤ 1+d by positivity) (show 0 ≤ f n from (exp_pos _).le)]

private def distNat (q m : ℕ) := m-q+(q-m)

private lemma dist_fiber (q n j : ℕ) :
    ((range n).filter fun m => distNat q m = j).card ≤ 2 := by
  have h : ((range n).filter fun m => distNat q m = j) ⊆ {q+j,q-j} := by
    intro m hm
    have he := (mem_filter.mp hm).2
    unfold distNat at he
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))

private lemma dist_cast (q m : ℕ) : (distNat q m:ℝ) = |(m:ℝ)-q| := by
  unfold distNat
  rcases le_total q m with h | h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma distance_tail (hM : 0 ≤ M) (hd : 1 ≤ d) (n : ℕ) :
    (∑ m ∈ range n, exp (-(|(m:ℝ)-M|/d))) ≤ 12*d := by
  let q := ⌊M⌋₊
  have hq : |M-(q:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hM))]
    linarith only [Nat.lt_floor_add_one M]
  have hd' := zero_lt_one.trans_le hd
  have he (m : ℕ) :
      exp (-(|(m:ℝ)-M|/d)) ≤ 3 * exp (-(distNat q m:ℝ)/d) := by
    have hl : -(|(m:ℝ)-M|/d) ≤ 1 + -(distNat q m:ℝ)/d := by
      rw [dist_cast]
      field_simp
      linarith only [hq,hd,abs_sub_le (m:ℝ) M q]
    exact (exp_le_exp.mpr hl).trans (by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le)
  have ht (m : ℕ) (hm : m ∈ range n) : distNat q m ∈ range (n+q) := by
    unfold distNat
    rw [mem_range] at hm ⊢
    omega
  refine (sum_le_sum (fun m _ => he m)).trans ?_
  rw [← sum_fiberwise_of_maps_to ht]
  calc
    _ ≤ ∑ j ∈ range (n+q), 6*exp (-(j:ℝ)/d) := by
      apply sum_le_sum
      intro j _
      rw [sum_eq_card_nsmul (b := 3*exp (-(j:ℝ)/d))
          (fun m hm => by rw [(mem_filter.mp hm).2]), nsmul_eq_mul]
      have hc : (((range n).filter fun m => distNat q m = j).card:ℝ) ≤ 2 :=
        by exact_mod_cast dist_fiber q n j
      linarith only [mul_le_mul_of_nonneg_right hc (exp_pos (-(j:ℝ)/d)).le]
    _ ≤ _ := by rw [← mul_sum]; linarith only [exp_tail hd (n+q)]

lemma deviation_sum {n : ℕ} {z w : ℝ} (hz : Small z) (hw : 0 < w)
    (hc : parameter z = n*w) (hg : 1 ≤ n*z^3) (N : ℕ) :
    (∑ m ∈ range N, exp (-deviation n m z)) ≤ 12*√(n*z) := by
  have hM : 0 ≤ meanEdges n z :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (mean_edges_eq hz hc).ge) (by positivity)
  have hs : 1 ≤ √(n*z) := by
    rw [le_sqrt zero_le_one (mul_nonneg (Nat.cast_nonneg _) hz.pos.le),one_pow]
    exact hg.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hz.pos.le (by linarith only [hz.small]) (by norm_num)) (by positivity))
  exact distance_tail hM hs N

end

end CliqueSubdivisions.Forest
