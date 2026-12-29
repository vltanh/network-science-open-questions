module

public import EdgeOrders.Terminal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

private theorem double_factorial (m : ℕ) :
    ((2*m).factorial : ℝ) = m.factorial * pairings m * 2^m :=
  (div_eq_iff (by positivity : (2:ℝ)^m ≠ 0)).mp (pairing_factorial m)

private theorem choose_real {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem paired_choose {M m : ℕ} (h : m ≤ M) :
    ((2*M).choose (2*m) : ℝ) * pairings m * pairings (M-m) =
      (M.choose m : ℝ) * pairings M := by
  have hh := choose_real (show 2*m ≤ 2*M by omega)
  rw [show 2*M-2*m = 2*(M-m) by omega,double_factorial m,double_factorial (M-m),
    double_factorial M,← choose_real h,show (2:ℝ)^M = 2^m * 2^(M-m) by
      rw [←pow_add,Nat.add_sub_of_le h]] at hh
  have h₀ : 0 < (m.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₁ : 0 < ((M-m).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply mul_right_cancel₀
    (show (m.factorial:ℝ)*(M-m).factorial*2^m*2^(M-m) ≠ 0 by positivity)
  linear_combination hh

private theorem tail_product {M m : ℕ} (h : m ≤ M) :
    pairings M = pairings (M-m) * ∏ j ∈ range m, (2*(M:ℝ)-2*j-1) := by
  have hp := prod_range_add (fun k => 2*(k:ℝ)+1) (M-m) m
  rw [Nat.sub_add_cancel h] at hp
  unfold pairings
  rw [hp,← prod_range_reflect (fun j => 2*(M:ℝ)-2*j-1) m]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Nat.cast_add,Nat.cast_sub h,Nat.cast_sub (by omega : j ≤ m-1),
    Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  ring

private theorem choose_grid {n m : ℕ} (h : 2*m ≤ n*(n-1)) :
    ((n*(n-1)/2).choose m : ℝ) * (∏ j ∈ range m, ((n:ℝ)*(n-1:ℝ)-2*j-1)) =
      ((n*(n-1)).choose (2*m) : ℝ) * pairings m := by
  let M := n*(n-1)/2
  have h₀ : 2*M = n*(n-1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h₁ : 2*(M:ℝ) = n*(n-1:ℝ) := by
    by_cases hn : 1 ≤ n
    · rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hn]
      exact_mod_cast h₀
    have hz : n = 0 := by omega
    simp [hz,M]
  have hm : m ≤ M := by omega
  have hp := paired_choose hm
  rw [tail_product hm,h₁,h₀] at hp
  apply mul_right_cancel₀ (pairings_pos (M-m)).ne'
  linear_combination -hp

private theorem row_product {n d : ℕ} (h : d ≤ n-1) (hn : 1 ≤ n) :
    ((n-1).choose d : ℝ) * d.factorial = ∏ i ∈ range d, (n-1-(i:ℝ)) := by
  rw [mul_comm,←Nat.cast_mul,←Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans h),Nat.cast_sub hn,Nat.cast_one]

theorem regular_scale_ratio {n d m : ℕ} (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    regularScale n d m = Real.exp (1/4) *
      (∏ i ∈ range d, (n-1-(i:ℝ)))^n /
        (∏ j ∈ range m, (n*(n-1:ℝ)-2*j-1)) := by
  have hd' : d ≤ n-1 := by omega
  have hm' : 2*m ≤ n*(n-1) := he ▸ Nat.mul_le_mul_left n hd'
  have h₁ : 0 < ((n*(n-1)).choose (2*m) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm')
  have h₂ := pairings_pos m
  have h₃ : 0 < (∏ j ∈ range m, (n*(n-1:ℝ)-2*j-1)) := by
    have h₄ : (2*m:ℝ) ≤ n*(n-1:ℝ) := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ n)]
      exact_mod_cast hm'
    refine prod_pos fun j hj => ?_
    have hj' : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast mem_range.mp hj
    linarith
  rw [regularScale,regularCount,← row_product hd' (by omega),mul_pow]
  field_simp
  linear_combination ((n-1).choose d:ℝ)^n *
    choose_grid hm'

private theorem scaled_product (k : ℕ) {c : ℝ} (hc : 0 < c) (g : ℕ → ℝ)
    (hg : ∀ i ∈ range k, g i < c) :
    0 < (∏ i ∈ range k, (c-g i)) ∧
    Real.log (∏ i ∈ range k, (c-g i)) =
        k * Real.log c - ∑ i ∈ range k, -Real.log (1-g i/c) := by
  have h (i : ℕ) (hi : i ∈ range k) : 0 < c-g i := sub_pos.mpr (hg i hi)
  refine ⟨prod_pos h,?_⟩
  rw [Real.log_prod (fun i hi => (h i hi).ne')]
  calc
    _ = ∑ i ∈ range k, (Real.log c - -Real.log (1-g i/c)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [show 1-g i/c = (c-g i)/c by field_simp,Real.log_div (h i hi).ne' hc.ne']
      ring
    _ = _ := by rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]

/-- Exact decomposition of the regular enumeration expression on the even and odd subgrids. -/
theorem gridScale (n d m : ℕ) (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    0 < regularScale n d m ∧
    Real.log (regularScale n d m) =
      1/4 + m * Real.log (1-1/(n:ℝ)) +
        (∑ j ∈ range m, -Real.log (1-(2*(j:ℝ)+1)/(n*(n-1:ℝ)))) -
        n * (∑ i ∈ range d, -Real.log (1-(i:ℝ)/(n-1:ℝ))) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < (n:ℝ)-1 := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have h₁ : (d:ℝ) ≤ n-1 := by
    have h : (d:ℝ)+1 ≤ n := by exact_mod_cast (show d+1 ≤ n by omega)
    linarith
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  obtain ⟨hp,hp'⟩ := scaled_product d hc (fun i => i)
    (fun i hi => (Nat.cast_lt.mpr (mem_range.mp hi)).trans_le h₁)
  obtain ⟨hq,hq'⟩ := scaled_product m (mul_pos hn hc) (fun j => 2*j+1) (by
    intro j hj
    have h₀ := mul_le_mul_of_nonneg_left h₁ hn.le
    have h₂ : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast mem_range.mp hj
    linarith)
  simp only [←sub_sub] at hq hq'
  rw [regular_scale_ratio hd hs he]
  refine ⟨by positivity,?_⟩
  rw [Real.log_div (by positivity) hq.ne',Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp,Real.log_pow,hp',hq',Real.log_mul hn.ne' hc.ne',
    show 1-1/(n:ℝ) = (n-1:ℝ)/n by field_simp,Real.log_div hc.ne' hn.ne']
  linear_combination Real.log (n-1:ℝ) * he'

end EdgeOrders
