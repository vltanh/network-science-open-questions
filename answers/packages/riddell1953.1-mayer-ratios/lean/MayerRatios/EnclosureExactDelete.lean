module

public import MayerRatios.CountTilt

@[expose] public section

namespace MayerRatios.Counts.Deletion

open Filter Topology Finset
open scoped Classical
noncomputable section

variable {q : ℕ → ℝ} {a B t : ℝ} {N m : ℕ}

/-- The deletion bound supplies a factorial majorant at every activity. -/
lemma factorial (ha : 0 < a) (hb : 0 < B)
    (hd : ∀ n : ℕ, (n+1:ℝ)*q (n+1) ≤ B*a*q n) (n : ℕ) :
    q n ≤ q 0 * (B*a)^n / n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,
      div_mul_eq_div_div_swap,le_div_iff₀ (by positivity),mul_comm]
    exact (hd n).trans (le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
      (le_of_eq (by ring)))

lemma weights (hq : ∀ n, 0 ≤ q n) (h₀ : 0 < q 0) (ha : 0 < a) (hb : 0 < B)
    (hd : ∀ n : ℕ, (n+1:ℝ)*q (n+1) ≤ B*a*q n) : Weights q := by
  refine ⟨hq,h₀,fun t => Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hq n) (by positivity)) (fun n => ?_)
    ((Real.summable_pow_div_factorial (B*a*Real.exp t)).mul_left (q 0))⟩
  rw [mul_pow,← mul_div_assoc,← mul_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (factorial ha hb hd n) (by positivity)

lemma step (hw : Weights q) (hd : ∀ n : ℕ, (n+1:ℝ)*q (n+1) ≤ B*a*q n)
    (ha : 0 < a) (ht : 2*B ≤ Real.exp t) (hN : a/2 ≤ N) :
    prob q t (N+1) ≤ Real.exp (2*t) * prob q t N := by
  have hp : 0 < (N:ℝ)+1 := by positivity
  have h : B*a ≤ ((N:ℝ)+1) * Real.exp t := by
    have he := mul_le_mul_of_nonneg_left ht ha.le
    have hn := mul_le_mul_of_nonneg_right hN (Real.exp_pos t).le
    linarith only [he,hn,Real.exp_pos t]
  have hr : q (N+1) ≤ Real.exp t * q N := by
    refine le_of_mul_le_mul_left ?_ hp
    rw [← mul_assoc]
    exact (hd N).trans (mul_le_mul_of_nonneg_right h (hw.nonneg N))
  rw [prob,prob,← mul_div_assoc,two_mul,Real.exp_add,pow_succ]
  refine div_le_div_of_nonneg_right ?_ (hw.total t).le
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ Real.exp t ^ N * Real.exp t)).trans
    (le_of_eq (by ring))

lemma iterate (hw : Weights q) (hd : ∀ n : ℕ, (n+1:ℝ)*q (n+1) ≤ B*a*q n)
    (ha : 0 < a) (ht : 2*B ≤ Real.exp t) (hN : a/2 ≤ N) (hm : N ≤ m) :
    prob q t m ≤ Real.exp (2*t*((m:ℝ)-N)) * prob q t N := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hn : a/2 ≤ m := hN.trans (by exact_mod_cast hm)
    refine (step hw hd ha ht hn).trans ?_
    rw [Nat.cast_succ,show 2*t*((m:ℝ)+1-N) = 2*t + 2*t*(m-N) by ring,
      Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

end
end MayerRatios.Counts.Deletion
