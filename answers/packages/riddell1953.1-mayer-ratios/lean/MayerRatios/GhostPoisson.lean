module

public import MayerRatios.GhostDefs

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Real

def activity (r : ℝ) := 65536 * exp (-(1/65536)) * r

def prefactor (N : ℕ) := exp (-(1/65536)) * (1/65536)^N / N.factorial

def mean (n : ℕ) : ℝ := ((n:ℝ)+1)/65536

def prob (n j : ℕ) : ℝ := exp (-mean n) * (mean n ^ j / j.factorial)

lemma prob_nonneg (n j : ℕ) : 0 ≤ prob n j := by
  unfold prob mean
  positivity

/-- The exponential generating sum with a weight per temporary leaf. -/
lemma prob_weight (n : ℕ) (x : ℝ) :
    HasSum (fun j => prob n j * x^j) (exp ((x-1) * mean n)) := by
  have h : HasSum (fun j : ℕ => (mean n*x)^j / j.factorial) (exp (mean n*x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he : (x-1)*mean n = -mean n + mean n*x := by ring
  rw [he,exp_add]
  refine (h.mul_left (exp (-mean n))).congr_fun fun j => ?_
  rw [prob,mul_pow]
  ring

lemma prob_sum (n : ℕ) : HasSum (prob n) 1 := by
  simpa using prob_weight n 1

lemma factorial_cancel (r : ℝ) (n j : ℕ) :
    prefactor (j+n) * activity r ^ n *
        (((j+n).choose n : ℝ) * ((n:ℝ)+1)^j * (n.factorial : ℝ)) =
      prob n j * r^n := by
  have h : exp (-mean n) =
      exp (-(1/65536)) * exp (-(1/65536)) ^ n := by
    rw [← exp_natCast_mul,← exp_add]
    unfold mean
    ring_nf
  rw [Nat.cast_choose ℝ (by omega : n ≤ j+n),Nat.add_sub_cancel,prob,h]
  unfold prefactor activity mean
  simp only [pow_add,div_pow,mul_pow,one_pow]
  field_simp

def penalty (n j : ℕ) : ℝ := exp (-(n:ℝ)/100) + exp (-(n:ℝ)/2048) * 2^j

lemma penalty_large {n j : ℕ} (h : n < 1024*j) : 1 ≤ penalty n j := by
  have ht : (n:ℝ) < 1024*j := by exact_mod_cast h
  have hl : 1/2 ≤ log 2 := by
    have h' := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h'
    linarith only [h']
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  rw [show (2:ℝ)^j = exp ((j:ℝ)*log 2) by rw [exp_natCast_mul,exp_log (by norm_num)],
    ←exp_add,one_le_exp_iff]
  linarith only [ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)]

lemma penalty_sum (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℝ, HasSum (fun j => prob n j * penalty n j) B ∧ B ≤ 4 * exp (-(1/524288))^n := by
  have h := ((prob_sum n).mul_left (exp (-(n:ℝ)/100))).add
    ((prob_weight n 2).mul_left (exp (-(n:ℝ)/2048)))
  refine ⟨_,h.congr_fun (fun j => by dsimp only [penalty]; ring),?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [←exp_natCast_mul,mul_one,←exp_add]
  unfold mean
  have h₁ := exp_le_exp.mpr (show -(n:ℝ)/100 ≤ n * (-(1/524288:ℝ)) by linarith)
  have h₂ := exp_le_exp.mpr (show -(n:ℝ)/2048 + (2-1)*(((n:ℝ)+1)/65536) ≤
    n * (-(1/524288:ℝ)) by linarith)
  linarith only [h₁,h₂,exp_pos ((n:ℝ) * (-(1/524288:ℝ)))]

lemma penalty_small {n : ℕ} (hn : n < 12) : 1 ≤ 4 * exp (-(1/524288))^n := by
  have h : (n:ℝ) < 12 := by exact_mod_cast hn
  rw [←exp_natCast_mul]
  linarith only [h,add_one_le_exp ((n:ℝ)* (-(1/524288:ℝ)))]

end
end MayerRatios.Ghost
