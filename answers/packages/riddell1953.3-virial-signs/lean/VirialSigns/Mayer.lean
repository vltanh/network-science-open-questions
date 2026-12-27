module

public import VirialSigns.Defs

/-! Finite renewal polynomials and the strict Mayer sign estimate. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {u w : ℕ → ℝ}

theorem renewal_nonneg (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (j : ℕ) :
    0 ≤ u j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [hr.1]; norm_num
    | succ n =>
      rw [hr.2]
      exact sum_nonneg (fun i _ => mul_nonneg (hw i) (ih (n-i) (by omega)))

/-- Restrict the first summation to factors lying to the left of the cut. -/
theorem renewal_supermultiplicative (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (m n : ℕ) :
    u m * u n ≤ u (m+n) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [hr.1,zero_add,one_mul]
    | succ k =>
      rw [hr.2,Nat.succ_add,hr.2,sum_mul]
      refine le_trans (b := ∑ i ∈ range (k+1), w (i+1)*u (k+n-i)) ?_ ?_
      · apply sum_le_sum
        intro i hi
        have h : i < k+1 := mem_range.mp hi
        rw [mul_assoc,show k+n-i = k-i+n by omega]
        exact mul_le_mul_of_nonneg_left (ih (k-i) (by omega)) (hw i)
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun i _ _ => mul_nonneg (hw i) (renewal_nonneg hr hw _))

/-- A partial renewal polynomial above one gives an exponential lower bound. -/
theorem renewal_lower (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1)) (k : ℕ) (hk : 0 < k)
    (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (hpoly : 1 ≤ ∑ i ∈ range k, w (i+1) / a^(i+1))
    (hstart : ∀ i < k, c*a^i ≤ u i) (j : ℕ) : c*a^j ≤ u j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < k
    · exact hstart j h
    obtain _ | n := j
    · omega
    calc
      c*a^(n+1) ≤ c*a^(n+1)*(∑ i ∈ range k, w (i+1) / a^(i+1)) :=
        le_mul_of_one_le_right (by positivity) hpoly
      _ = ∑ i ∈ range k, w (i+1)*(c*a^(n-i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hki := mem_range.mp hi
        rw [show n+1 = n-i+(i+1) by omega,pow_add]
        field_simp
      _ ≤ ∑ i ∈ range k, w (i+1)*u (n-i) := by
        exact sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (ih (n-i) (by omega)) (hw i))
      _ ≤ u (n+1) := by
        rw [hr.2]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun i _ _ => mul_nonneg (hw i) (renewal_nonneg hr hw _))

/-- Lower bounds in millionths of the normalized unit. -/
private def v (i : ℕ) : ℝ :=
  ([0,1000000,265625,245730,287370,375700,407712,457032,514319,577110,
    647825,727271,816424,916509,1028866,1154996,1296589,1455540,1633977,1834289].getD i 0 : ℕ)
    / 1000000

private def d (i : ℕ) : ℝ :=
  ([1000000,1000000,1265625,1776980,2646261,4092343,6379028,9967212,
    15582681,24362313,38088259,59546867,93094560,145542218,227537746,
    355727843,556137600,869454094,1359286663].getD i 0 : ℕ) / 1000000

private theorem next_v (i : ℕ) (hi : i < 14) :
    v (i+6) ≤ 7/8*v (i+5) + 1/5*v (i+4) + 7/80*v (i+3) := by
  interval_cases i <;> norm_num [v,List.getD]

set_option maxHeartbeats 2000000 in
private theorem next_d (i : ℕ) (hi : i < 18) :
    d (i+1) ≤ ∑ j ∈ range (i+1), v (j+1) * d (i-j) := by
  interval_cases i <;> norm_num [sum_range_succ,v,d,List.getD]

set_option maxHeartbeats 600000 in
private theorem at_rate :
    1.0003 < ∑ i ∈ range 19, v (i+1)/(25/16:ℝ)^(i+1) := by
  norm_num [sum_range_succ,v,List.getD]

private theorem start (i : ℕ) (hi : i < 19) : 0.438*(25/16:ℝ)^i < d i := by
  interval_cases i <;> norm_num [d,List.getD]

private theorem weight_bound
    (h₁ : w 1 = 1) (h₂ : w 2 = 17/64) (h₃ : 0.24573 ≤ w 3)
    (h₄ : 0.28737 ≤ w 4) (h₅ : 0.3757 ≤ w 5)
    (hstep : ∀ k, 7/8*w (k+5) + 1/5*w (k+4) + 7/80*w (k+3) ≤ w (k+6))
    (i : ℕ) (hi : 1 ≤ i) (hi' : i < 20) : v i ≤ w i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < 6
    · interval_cases i <;> norm_num [v,List.getD,h₁,h₂] <;> linarith only [h₃,h₄,h₅]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ i by omega)
    exact (next_v k (by omega)).trans (le_trans (by
      linarith only [ih (k+5) (by omega) (by omega) (by omega),
        ih (k+4) (by omega) (by omega) (by omega),
        ih (k+3) (by omega) (by omega) (by omega)]) (hstep k))

private theorem renewal_bound (hr : Renewal w u) (hw : ∀ j, 0 ≤ w (j+1))
    (hv : ∀ i, 1 ≤ i → i < 20 → v i ≤ w i) (i : ℕ) (hi : i < 19) : d i ≤ u i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => norm_num [d,List.getD,hr.1]
    | succ i =>
      rw [hr.2]
      refine le_trans (next_d i (by omega)) (sum_le_sum ?_)
      intro j hj
      have hj' := mem_range.mp hj
      exact mul_le_mul (hv (j+1) (by omega) (by omega))
        (ih (i-j) (by omega) (by omega)) (by unfold d; positivity) (hw j)

/-- The continuation inequality and the Lagrange diagonal bounds
yield a lower bound at every order. -/
theorem mayer_estimate (V : ℝ) (hV : 0 < V) (b w : ℕ → ℝ)
    (hr : Renewal w (fun j : ℕ => (-1:ℝ)^j * ((j:ℝ)+1) * b (j+1) / V^j))
    (hw : ∀ j, 0 ≤ w (j+1))
    (hstep : ∀ k, 7/8*w (k+5) + 1/5*w (k+4) + 7/80*w (k+3) ≤ w (k+6))
    (B₄ B₅ B₆ : ℝ)
    (hb₄ : 0.2869425 ≤ B₄) (hb₅ : B₅ < 0.1126) (hb₆ : 0.01 < B₆)
    (h₁ : w 1 = 1) (h₂ : w 2 = 17/64)
    (h₃ : w 3 = 19/96 + B₄/6)
    (h₄ : w 4 = 3*w 3 - 3613/8192 - 5*B₅/64)
    (h₅ : w 5 = 4*w 4 - 79*w 3/16 + 4497/10240 + 3*B₆/80)
    (j : ℕ) :
    7/16 * (25/16*V)^j ≤ (-1:ℝ)^j * ((j:ℝ)+1) * b (j+1) := by
  have t₃ : 0.24573 ≤ w 3 := by linarith only [h₃,hb₄]
  have t₄ : 0.28737 ≤ w 4 := by linarith only [h₄,h₃,hb₄,hb₅]
  have t₅ : 0.3757 ≤ w 5 := by linarith only [h₅,h₄,h₃,hb₄,hb₅,hb₆]
  have hv := weight_bound h₁ h₂ t₃ t₄ t₅ hstep
  have hp : 1 ≤ ∑ i ∈ range 19, w (i+1)/(25/16:ℝ)^(i+1) := by
    refine le_trans (le_trans (by norm_num : (1:ℝ) ≤ 1.0003) at_rate.le) (sum_le_sum ?_)
    intro i hi
    have h := mem_range.mp hi
    exact div_le_div_of_nonneg_right (hv (i+1) (by omega) (by omega)) (by positivity)
  have he := renewal_lower hr hw 19 (by decide) (25/16:ℝ) (7/16) (by norm_num)
    (by norm_num) hp (fun i hi => le_trans (le_trans
      (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ)/16 ≤ 0.438) (by positivity))
      (start i hi).le) (renewal_bound hr hw hv i hi)) j
  rw [mul_pow, ← mul_assoc]
  exact (le_div_iff₀ (pow_pos hV j)).mp he

end

end VirialSigns
