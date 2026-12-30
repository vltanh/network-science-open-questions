module

public import MayerRatios.RareTilt

@[expose] public section

namespace MayerRatios.Rare

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n l : ℕ} {d : ℕ} {f : Space d → ℝ}

open Real

lemma base_power (h₂ : 9/8 ≤ rooted f 2) (h₀ : rooted f 0 = 1) (h₁ : rooted f 1 = 1)
    (hjoin : ∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) (n : ℕ) :
    (9/8:ℝ)^(n/2) ≤ rooted f n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [h₀]
  | one => norm_num [h₁]
  | more n ih _ =>
    rw [Nat.add_div_right _ (by norm_num : 0 < 2),pow_succ]
    exact (mul_le_mul ih h₂ (by positivity) ((by positivity : (0:ℝ) ≤ (9/8)^(n/2)).trans ih)).trans
      (hjoin n 2)

lemma base_exponential (n : ℕ) : exp ((n-1:ℝ)/18) ≤ (9/8:ℝ)^(n/2) := by
  have h : 1/9 ≤ log (9/8) := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < (9/8)⁻¹ by norm_num)
    rw [log_inv] at hh
    norm_num at hh
    linarith
  have hn : (n:ℝ) ≤ 2 * (↑(n/2) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n/2) + 1 by omega)
  have hl : (n-1:ℝ)/18 ≤ (↑(n/2) : ℝ)*log (9/8) := by
    linarith only [hn,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (n/2))]
  refine (exp_le_exp.mpr hl).trans_eq ?_
  rw [exp_natCast_mul,exp_log (by norm_num)]

lemma parameter : exp (-6) ≤ 1/200 := by
  have h : 5/2 ≤ exp 1 := by linarith [quadratic_le_exp_of_nonneg (x := 1) zero_le_one]
  have hp : (200:ℝ) ≤ exp 6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) h 6
    rw [←exp_natCast_mul] at hh
    norm_num at hh
    linarith
  rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
  exact hp

lemma rate_bound {x : ℝ} (hx : 12 ≤ x) :
    exp (x/100) * (exp (3*x/100) * exp ((2*x+1)*exp (-6))) ≤ exp ((x-1)/18) := by
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [hx,mul_le_mul_of_nonneg_left parameter (by linarith : 0 ≤ 2*x+1)]

lemma penalty {x : ℝ} (hl : (l:ℝ) < 1/400*x) :
    1 ≤ exp (3*x/100)*(exp (-6)^l * exp (-6)^l) := by
  rw [←exp_natCast_mul,←exp_add,←exp_add,one_le_exp_iff]
  linarith

/-- The entire contribution of trees with fewer than n/400 leaves is exponentially
small relative to the mass obtained by joining trees of size two. -/
lemma rare_exponential (hf : Repulsive f) (hn : Fintype.card ι = n) (hn' : 12 ≤ n) :
    exp (n/100:ℝ) *
      (∑ t : Tree ι, if (#t.leaves:ℝ) < 1/400*n then t.integralWeight f else 0) ≤
      n.factorial * (9/8:ℝ)^(n/2) := by
  let s := exp (-6)
  have hs : 0 ≤ s := (exp_pos _).le
  have hcap (t : Tree ι) :
      (if (#t.leaves:ℝ) < 1/400*n then t.integralWeight f else 0) ≤
        exp (3*n/100) * (s^t.leaves.card*s^t.leaves.card) := by
    split
    · rename_i h
      exact (t.integral_range hf).2.trans (penalty h)
    · positivity
  have hsum := sum_le_sum (s := univ) fun t _ => hcap t
  rw [←mul_sum] at hsum
  have ht := hsum.trans (mul_le_mul_of_nonneg_left (tilt hn hs) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
  have hb := (rate_bound (show 12 ≤ (n:ℝ) by exact_mod_cast hn')).trans (base_exponential n)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  unfold s
  ring

lemma rare_bound (hf : Repulsive f) (hn : Fintype.card ι = n) (hn' : 20000 ≤ n) :
    (n:ℝ) * (∑ t : Tree ι, if (#t.leaves:ℝ) < 1/400*n then t.integralWeight f else 0) ≤
      n.factorial * (9/8:ℝ)^(n/2) := by
  have hx : 20000 ≤ (n:ℝ) := by exact_mod_cast hn'
  have h : (n:ℝ) ≤ exp (n/100:ℝ) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hx)]
  refine (mul_le_mul_of_nonneg_right h (sum_nonneg fun t _ => ?_)).trans
    (rare_exponential hf hn (by omega))
  split
  · exact (t.integral_range hf).1
  · exact le_rfl

end
end MayerRatios.Rare
