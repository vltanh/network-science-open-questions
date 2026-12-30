module

public import MayerRatios.BranchAllocate

@[expose] public section

namespace MayerRatios.Fork

open Finset
open scoped Classical
noncomputable section

def multiple (p : ℝ) (a : ℕ → ℝ) (n : ℕ) := p * a n

lemma at_zero (a : ℕ → ℝ) (p : ℝ) :
    convolution a (atom 0 p) = multiple p a := by
  funext n
  rw [convolution,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp [multiple,atom,mul_comm]
  · intro i hi h
    have h' : n - i ≠ 0 := by have := mem_range.mp hi; omega
    simp [atom,h']

lemma at_succ (k : ℕ) (p : ℝ) : atom (k+1) p = forward (atom k p) := by
  funext n
  cases n <;> simp [forward,atom]

lemma conv_shift (a b : ℕ → ℝ) :
    convolution a (forward b) = forward (convolution a b) := by
  funext n
  cases n with
  | zero => simp [convolution,forward]
  | succ n =>
    rw [convolution,sum_range_succ]
    simp only [Nat.sub_self,forward,ite_true,mul_zero,add_zero,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,convolution]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [ite_eq_right (by omega),show n+1-i-1 = n-i by omega]

lemma shift_conv (a b : ℕ → ℝ) :
    convolution (forward a) b = forward (convolution a b) := by
  funext n
  cases n with
  | zero => simp [convolution,forward]
  | succ n =>
    rw [convolution,sum_range_succ']
    simp [forward,convolution]

lemma shift_scaled (p : ℝ) (a : ℕ → ℝ) :
    forward (multiple p a) = multiple p (forward a) := by
  funext n
  cases n <;> simp [forward,multiple]

lemma conv_scaled (a b : ℕ → ℝ) (p : ℝ) :
    convolution a (multiple p b) = multiple p (convolution a b) := by
  funext n
  simp only [convolution,multiple,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma scaled_conv (a b : ℕ → ℝ) (p : ℝ) :
    convolution (multiple p a) b = multiple p (convolution a b) := by
  funext n
  simp only [convolution,multiple,mul_sum,mul_assoc]

lemma add_conv (a b c : ℕ → ℝ) :
    convolution (a+b) c = convolution a c + convolution b c := by
  funext n
  simp [convolution,add_mul,sum_add_distrib]

lemma one_step (a : ℕ → ℝ) : convolution a (atom 1 1) = forward a := by
  rw [show atom 1 1 = forward (atom 0 1) from at_succ 0 1,conv_shift,at_zero]
  simp [show multiple 1 a = a by ext n; simp [multiple]]

lemma two_steps (a : ℕ → ℝ) (p : ℝ) :
    convolution a (atom 2 p) = multiple p (forward (forward a)) := by
  rw [show atom 2 p = forward (atom 1 p) from at_succ 1 p,
    show atom 1 p = forward (atom 0 p) from at_succ 0 p,conv_shift,conv_shift,at_zero,
    shift_scaled,shift_scaled]

/-- The first terms allow either mark to coincide with the common ancestor.
The last term retains the ordered pair of children with weight p. -/
def armSeries (a : ℕ → ℝ) (p : ℝ) :=
  forward a + forward a + multiple p (forward (forward (convolution a a)))

lemma expand_options (a : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    convolution (armSeries a p) a (n+1) =
      2 * convolution a a n + p * forward (convolution (convolution a a) a) n := by
  rw [armSeries,add_conv,add_conv,scaled_conv,shift_conv,shift_conv,shift_conv]
  simp only [Pi.add_apply,multiple,show ∀ g, forward g (n+1) = g n from
    fun g => by simp [forward]]
  ring

end
end MayerRatios.Fork
