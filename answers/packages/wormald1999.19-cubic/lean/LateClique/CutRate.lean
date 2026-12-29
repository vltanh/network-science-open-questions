module

public import LateClique.Leading
public import LateClique.Isolation

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}
variable {C K B x : ℝ}
open Filter Topology

lemma choose_bound (hj : 1 ≤ j) (hn : j ≤ n) :
    (n.choose j:ℝ) ≤ (exp 1 * n / j)^j := by
  have hn' : 0 < n := hj.trans hn
  have h₁ : ((j:ℝ)/n)^j * 1^(n-j) * n.choose j ≤ ((j:ℝ)/n+1)^n := by
    rw [add_pow]
    exact single_le_sum (f:=fun m => ((j:ℝ)/n)^m * 1^(n-m) * n.choose m)
      (fun m _ => by positivity) (mem_range.mpr (by omega))
  rw [one_pow,mul_one] at h₁
  have h₂ := h₁.trans (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp ((j:ℝ)/n)) n)
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((j:ℝ)/n)^j)
  rw [← mul_pow]
  refine h₂.trans (le_of_eq ?_)
  rw [show (j:ℝ)/n * (exp 1*n/j) = exp 1 by field_simp,
    ← Real.exp_natCast_mul,mul_one]

def cutRate (d : ℕ) (C : ℝ) (j n : ℕ) :=
  C / (log (((n-j:ℕ):ℝ)/j))^(d-1)

def separatedRate (d : ℕ) (C : ℝ) :=
  ∀ j m : ℕ, 1 ≤ j → C*j ≤ m →
    process d (fun G => separated G (leftSide j m)) ≤
      (C*j / (m * (log ((m:ℝ)/j))^(d-1)))^j

lemma cut_rate (h : separatedRate d C) (hC : 0 < C) (hj : 1 ≤ j)
    (hm : 2*j ≤ n) (hc : C*j ≤ ((n-j:ℕ):ℝ))
    (hl : 0 < log (((n-j:ℕ):ℝ)/j)) :
    finalMean (V:=Fin n) d (cutNumber j) ≤ (cutRate d (2*C*exp 1) j n)^j := by
  rw [mean_cuts]
  refine (mul_le_mul (choose_bound hj (by omega : j ≤ n)) (h _ _ hj hc)
    (prob_bounds _ _ _ _).1 (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have he : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-j) by omega)
  have hm' : 0 < n-j := by omega
  rw [cutRate]
  field_simp
  nlinarith

lemma rate_parameters (hC : 0 < C) (hK : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ ∀ j n : ℕ, 1 ≤ j → j ≤ n → (j:ℝ) ≤ η*n →
      2*j ≤ n ∧ C*j ≤ ((n-j:ℕ):ℝ) ∧ 2 ≤ ((n-j:ℕ):ℝ)/j ∧
      4*K+2 ≤ log (((n-j:ℕ):ℝ)/j) := by
  let A := 2+C+exp (4*K+2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A⁻¹,by positivity,?_⟩
  intro j n hj hn hu
  rw [le_inv_mul_iff₀ hA] at hu
  have h₁ := Real.add_one_le_exp (4*K+2)
  have h₂ : (2:ℝ)*j ≤ n := by
    unfold A at hu
    nlinarith
  refine ⟨by exact_mod_cast h₂,?_,?_,?_⟩
  · rw [Nat.cast_sub hn]
    unfold A at hu
    nlinarith
  · rw [le_div_iff₀ (by positivity : 0 < (j:ℝ)),Nat.cast_sub hn]
    unfold A at hu
    nlinarith
  · have hm : 0 < n-j := by
      have : 2*j ≤ n := by exact_mod_cast h₂
      omega
    rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity : 0 < (j:ℝ)),
      Nat.cast_sub hn]
    unfold A at hu
    nlinarith

lemma rate_quarter (hd : 2 ≤ d) (hK : 0 < K) (h : 4*K+2 ≤ log (((n-j:ℕ):ℝ)/j)) :
    cutRate d K j n ≤ 1/4 := by
  have hh : 1 ≤ log (((n-j:ℕ):ℝ)/j) := by linarith
  have he : log (((n-j:ℕ):ℝ)/j) ≤ log (((n-j:ℕ):ℝ)/j)^(d-1) := by
    simpa using pow_le_pow_right₀ hh (show 1 ≤ d-1 by omega)
  rw [cutRate,div_le_iff₀ (by linarith)]
  linarith

lemma ratio_log (hj : 1 ≤ j) (hm : 2*j ≤ n)
    (h : 2 ≤ ((n-j:ℕ):ℝ)/j) (hl : j^2 ≤ n) :
    log n ≤ 4*log (((n-j:ℕ):ℝ)/j) := by
  let x := ((n-j:ℕ):ℝ)/j
  have hh : 0 < x := lt_of_lt_of_le (by norm_num) h
  have hn : 0 < n := by omega
  have he : (n:ℝ) ≤ 4*x^2 := by
    have h₁ : (j:ℝ)^2 ≤ n := by exact_mod_cast hl
    have h₂ : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-j) by omega)
    unfold x
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < (j:ℝ)^2)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n:ℝ)),
      pow_le_pow_left₀ (show 0 ≤ (n:ℝ) by positivity) h₂ 2]
  have hx : 4 ≤ x^2 := by change 2 ≤ x at h; nlinarith
  have h₁ : (n:ℝ) ≤ x^4 := by
    rw [show x^4 = x^2*x^2 by ring]
    exact he.trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h₁

end LateClique
