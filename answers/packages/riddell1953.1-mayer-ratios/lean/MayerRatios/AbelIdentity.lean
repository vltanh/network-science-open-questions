module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Abel

open Finset
open scoped Classical
noncomputable section

/-- Abel's polynomial a(a+k)^(k-1), with the constant polynomial at k = 0. -/
def B : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, a => a * (a + (k+1:ℝ))^k

lemma derivative_B (k : ℕ) (a : ℝ) :
    HasDerivAt (B (k+1)) ((k+1:ℝ) * B k (a+1)) a := by
  cases k with
  | zero => simpa [B,show B 1 = fun x => x by funext x; simp [B]] using hasDerivAt_id' a
  | succ k =>
    change HasDerivAt (fun x => x * (x + ((k+1:ℕ) + 1:ℝ))^(k+1)) _ _
    convert (hasDerivAt_id' a).mul
      (((hasDerivAt_id' a).add_const ((k+1:ℕ) + 1:ℝ)).pow (k+1)) using 1
    simp only [B,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply]
    rw [pow_succ]
    ring

def binomial (n : ℕ) (b a : ℝ) :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ) * B k a * (b + (↑(n-k):ℝ))^(n-k)

lemma binomial_zero (n : ℕ) (b : ℝ) : binomial n b 0 = (b+n)^n := by
  rw [binomial,sum_range_succ']
  simp [B]

lemma derivative_binomial (n : ℕ) (b a : ℝ) :
    HasDerivAt (binomial (n+1) b) ((n+1:ℝ) * binomial n b (a+1)) a := by
  have hs : binomial (n+1) b = fun x =>
      (∑ k ∈ range (n+1), ((n+1).choose (k+1):ℝ) * B (k+1) x * (b + (↑(n-k):ℝ))^(n-k)) +
        (b + (↑(n+1:ℕ):ℝ))^(n+1) := by
    funext x
    rw [binomial,sum_range_succ']
    simp [Nat.succ_sub_succ_eq_sub,B]
  rw [hs,binomial,mul_sum]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum (u := range (n+1))
    (A := fun k x => ((n+1).choose (k+1):ℝ) * B (k+1) x * (b + (↑(n-k):ℝ))^(n-k))
    (A' := fun k => (n+1:ℝ) * ((n.choose k:ℝ) * B k (a+1) * (b + (↑(n-k):ℝ))^(n-k)))
    fun k _ => ?_)
  convert ((derivative_B k a).const_mul ((n+1).choose (k+1):ℝ)).mul_const
    ((b + (↑(n-k):ℝ))^(n-k)) using 1
  have hc : (n+1:ℝ) * n.choose k = ((n+1).choose (k+1):ℝ) * (k+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  simp only [← mul_assoc,hc]

/-- Abel's binomial identity. -/
lemma identity (n : ℕ) (b a : ℝ) : binomial n b a = (a+b+n)^n := by
  induction n generalizing a with
  | zero => simp [binomial,B]
  | succ n ih =>
    let F := fun x : ℝ => binomial (n+1) b x - (x+b+(↑(n+1:ℕ):ℝ))^(n+1)
    have hd (x : ℝ) : HasDerivAt F 0 x := by
      convert (derivative_binomial n b x).sub
        ((((hasDerivAt_id' x).add_const b).add_const (↑(n+1:ℕ):ℝ)).pow (n+1)) using 1
      simp only [ih,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      ring
    have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) a 0
    simpa only [F,binomial_zero,zero_add,sub_self,sub_eq_zero] using h

end
end MayerRatios.Abel
