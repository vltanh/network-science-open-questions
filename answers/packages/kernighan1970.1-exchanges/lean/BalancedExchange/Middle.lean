module

public import BalancedExchange.Short

@[expose] public section
open Finset
namespace BalancedExchange

/-- The largest drop in the sum of squares from balancing two counts. -/
def pairCost (x y : ℤ) : ℤ := (x-y)^2 / 2

def excess (x m : ℤ) : ℤ := (x-m)*(x-m-1)

theorem excess_nonneg (x m : ℤ) : 0 ≤ excess x m := by
  unfold excess
  by_cases h : x ≤ m
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem pairCost_comm (x y : ℤ) : pairCost x y = pairCost y x := by
  unfold pairCost
  rw [show (x-y)^2 = (y-x)^2 by ring]

theorem pairCost_nn (x y : ℤ) : 0 ≤ pairCost x y := by
  have := sq_nonneg (x-y)
  unfold pairCost
  omega

theorem ends (a b : ℤ) :
    excess a ((a+b)/2) + excess b ((a+b)/2) = pairCost a b := by
  let m := (a+b)/2
  have id : 2 * (excess a m + excess b m) =
      (a-b)^2 + (a+b-2*m)*(a+b-2*m-2) := by unfold excess; ring
  have e : a+b-2*m = 0 ∨ a+b-2*m = 1 := by unfold m; omega
  change excess a m + excess b m = _
  unfold pairCost
  rcases e with h | h <;> rw [h] at id <;> omega

theorem mid_pair {a b x : ℤ} (ax : a ≤ x) (xb : x ≤ b) :
    excess x ((a+b)/2) ≤ pairCost x a + pairCost x b := by
  let m := (a+b)/2
  change excess x m ≤ _
  by_cases h : x ≤ m
  · apply le_add_of_nonneg_of_le (pairCost_nn _ _)
    have ge : 2*(m-x) ≤ b-x := by unfold m at *; omega
    have sq := mul_self_le_mul_self (show 0 ≤ 2*(m-x) by omega) ge
    have nn := excess_nonneg m x
    have bound : 2 * excess x m ≤ (x-b)^2 := by
      unfold excess at *
      linarith
    unfold pairCost
    omega
  · apply le_add_of_le_of_nonneg _ (pairCost_nn _ _)
    have ge : 2*(x-m)-1 ≤ x-a := by unfold m at *; omega
    have sq := mul_self_le_mul_self (show 0 ≤ 2*(x-m)-1 by omega) ge
    have nn := excess_nonneg x m
    have bound : 2 * excess x m ≤ (x-a)^2 := by
      unfold excess at *
      linarith
    unfold pairCost
    omega

theorem Rounded.pay {d r : ℤ} (ok : Rounded d r) :
    (↑(d^2 / 2 : ℤ) : ℝ) ≤ 2 * charge d r := by
  let t := |d|
  let u := |r|
  have eq : d^2 = t^2 := by simp [t, sq_abs]
  have near : t - 1 ≤ 2*u ∧ 2*u ≤ t + 1 := by
    unfold Rounded at ok
    simp only [t, u, abs_eq_max_neg]
    omega
  have cmp : t^2 / 2 ≤ 2*u*(t-1) := by
    by_cases h : t ≤ 2
    · have nn : 0 ≤ t := abs_nonneg _
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with z | z | z <;>
        rw [z] at near ⊢ <;> norm_num <;> omega
    have le := mul_le_mul_of_nonneg_right near.1 (show 0 ≤ t-1 by omega)
    have aux : t^2 ≤ 2 * (2*u*(t-1)) + 1 := by
      linarith [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ t-1 by omega)]
    omega
  rw [eq, charge, ← mul_assoc]
  exact_mod_cast cmp

end BalancedExchange
