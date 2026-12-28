module

public import TreePrimes.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreePrimes


lemma odds_succ (k : ℕ) : odds (k+1) = (2*k+1) * odds k := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold odds
    rw [show 2*(k+1+1)-1 = 2*(k+1)-1+2 by omega, Nat.doubleFactorial_add_two]
    rw [show 2*(k+1)-1+2 = 2*(k+1)+1 by omega]

lemma odds_pos (k : ℕ) : 0 < odds k := Nat.doubleFactorial_pos _

lemma term_ne (n j : ℕ) : term n j ≠ 0 := by
  have h := odds_pos (2*n-j-1)
  have hf := Nat.factorial_pos (n-2*j)
  have hg := Nat.factorial_pos j
  unfold term
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) (by positivity)

/-- The normalized gamma moments give the double factorial sum. See `lem:expansion`. -/
theorem expansion (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range (n/2+1), integrated n j = coeff n := by
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hx : (2:ℚ)^(2*n-j-1) * 2 = 2^(n-2*j) * 2^j * 2^n := by
    rw [← pow_succ, ← pow_add, ← pow_add, show 2*n-j-1+1 = n-2*j+j+n by omega]
  have hf := Nat.factorial_pos (n-2*j)
  have hg := Nat.factorial_pos j
  rw [integrated, moment, term, show (-4/3:ℚ) = 2*(-2/3) by norm_num, mul_pow]
  field_simp
  linear_combination -(odds (2*n-j-1):ℚ) * hx

/-- The term ratio equals the Gauss ratio through the last required index. See `lem:adjacent`. -/
theorem adjacent (n j : ℕ) (hj : j < n/2) :
    term n (j+1) = term n j * ratio n j := by
  let a := 2*n-(j+1)-1
  let m := n-2*(j+1)
  have ha : 2*n-j-1 = a+1 := by unfold a; omega
  have hm : n-2*j = m+2 := by unfold m; omega
  have hc : (a:ℚ) = 2*(n:ℚ)-j-2 := by
    have h : (a:ℚ) + j + 2 = 2*(n:ℚ) := by exact_mod_cast (show a+j+2=2*n by unfold a; omega)
    linarith
  have hd : (m:ℚ) = (n:ℚ)-2*j-2 := by
    have h : (m:ℚ)+2*j+2=n := by exact_mod_cast (show m+2*j+2=n by unfold m; omega)
    linarith
  have hl : 3/2-2*(n:ℚ)+j = -((2*(a:ℚ)+1)/2) := by linarith
  have hf := Nat.factorial_pos m
  have hg := Nat.factorial_pos j
  rw [term, term, ha, hm, odds_succ, Nat.factorial_succ (m+1), Nat.factorial_succ m,
    Nat.factorial_succ j, ratio, pow_succ]
  change (-2/3:ℚ)^j * _ * (odds a:ℚ) / (2^n*(m.factorial:ℚ)*_) = _
  push_cast
  rw [hl]
  field_simp
  rw [hd]
  ring

/-- A terminating Gauss polynomial gives the coefficient. See `thm:formula`. -/
theorem formula (n : ℕ) :
    coeff n = (odds (2*n-1):ℚ) / (2^n * (n.factorial:ℚ)) * gauss n := by
  have he (j : ℕ) (hj : j ≤ n/2) :
      term n j = term n 0 * ∏ i ∈ range j, ratio n i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [adjacent n j (by omega), ih (by omega), prod_range_succ, mul_assoc]
  rw [coeff, gauss, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [he j (by omega)]
  simp [term]

end TreePrimes
