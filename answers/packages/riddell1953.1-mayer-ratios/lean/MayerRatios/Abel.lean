module

public import MayerRatios.AbelIdentity
public import MayerRatios.Rods

@[expose] public section

namespace MayerRatios.Abel

open Finset ShiftRoot
open scoped Classical
noncomputable section

def scale (n : ℕ) := (2:ℝ)^n * n.factorial

def q (n : ℕ) := rod n / (n+1:ℝ)

lemma scale_rod (n : ℕ) : scale n * rod n = (n+1:ℝ)^n := by
  rw [rod,scale,mul_div_cancel₀ _ (by positivity)]

lemma scale_q (n : ℕ) : scale n * q n = B n 1 := by
  rw [q,← mul_div_assoc,scale_rod]
  cases n with
  | zero => norm_num [B]
  | succ n =>
    rw [pow_succ,mul_div_cancel_right₀ _ (by positivity),B,one_mul]
    push_cast
    ring

lemma scale_split {n k : ℕ} (hk : k ≤ n) :
    scale (n+1) = ((n+1).choose k:ℝ) * scale k * scale (n-k) * 2 * ((↑(n-k):ℝ)+1) := by
  have hc : ((n+1).choose k:ℝ) * k.factorial * (n+1-k).factorial = (n+1).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hk)
  rw [show n+1-k = n-k+1 from Nat.succ_sub hk,Nat.factorial_succ (n-k),
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hc
  have hp : (2:ℝ)^(n+1) = 2^k * 2^(n-k) * 2 := by
    rw [← pow_add,Nat.add_sub_of_le hk,pow_succ]
  rw [scale,scale,scale,hp,← hc]
  ring

lemma term_eq {n k : ℕ} (hk : k ≤ n) :
    scale (n+1) * (q k * rod (n-k) / 2) =
      ((n+1).choose k:ℝ) * B k 1 * (↑(n+1-k):ℝ)^(n+1-k) := by
  rw [scale_split hk,show n+1-k = n-k+1 from Nat.succ_sub hk,Nat.cast_add,Nat.cast_one,
    pow_succ,← scale_q,← scale_rod]
  ring

lemma recursion (n : ℕ) : rod n = q n + forward (convolution q rod) n / 2 := by
  cases n with
  | zero => simp [q,forward]
  | succ n =>
    have h := identity (n+1) 0 1
    rw [binomial,sum_range_succ] at h
    simp only [zero_add,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,one_mul,
      add_zero] at h
    apply mul_left_cancel₀ (show scale (n+1) ≠ 0 by unfold scale; positivity)
    rw [scale_rod,mul_add,scale_q,forward,ite_eq_right (by omega),Nat.add_sub_cancel,convolution,
      sum_div,mul_sum]
    rw [sum_congr rfl (fun k hk => term_eq (Nat.le_of_lt_succ (mem_range.mp hk)))]
    rw [add_comm,add_comm (B (n+1) 1)]
    exact h.symm

end
end MayerRatios.Abel

namespace MayerRatios

/-- The rod equation in coefficients. -/
theorem rodRecursion {a : ℝ} (ha : 0 < a) (n : ℕ) :
    let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
    let q := fun j : ℕ => u j / (j+1:ℝ)
    u n = q n + forward (convolution q u) n / 2 := by
  have he : rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0) = ShiftRoot.rod :=
    funext (hardRods ha).2.2.1
  rw [he]
  exact Abel.recursion n

end MayerRatios
