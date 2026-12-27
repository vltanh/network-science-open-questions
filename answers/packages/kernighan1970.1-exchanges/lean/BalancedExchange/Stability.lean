module

public import BalancedExchange.Occupancy

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {n : ℕ} {g : B → B → ℝ} {w : V → V → ℝ}
  {L : Finset (Finset V)} {a : V → ℝ} {c : Finset V → ℝ}

theorem total_count (p : V → B) (S : Finset V) :
    (∑ i, (↑(#(S ∩ block p i)) : ℝ)) = ↑(#S) := by
  have h (A : Finset V) : (∑ u ∈ A, if u ∈ S then (1 : ℝ) else 0) = ↑(#(S ∩ A)) := by
    rw [← sum_filter, show A.filter (· ∈ S) = S ∩ A by ext; grind]
    simp
  have eq := reindex p (fun u => if u ∈ S then (1 : ℝ) else 0)
  simpa only [h, inter_univ] using eq

variable [Nonempty B]

theorem energy_bound (p q : V → B) (pos : ∀ S ∈ L, 0 ≤ c S) :
    2 * (energy L c p - energy L c q) ≤
      ∑ i, ∑ j, budget L c (block p i) (block p j) (block p i) (block p j) := by
  let x (S : Finset V) (i : B) := #(S ∩ block p i)
  let y (S : Finset V) (i : B) := #(S ∩ block q i)
  unfold energy
  rw [← sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ L, ∑ i, ∑ j, c S * spread (x S i) (x S j) := by
      refine sum_le_sum fun S hs => ?_
      rw [← mul_sub, mul_left_comm]
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (occupancy (x S) (y S) ((total_count p S).trans (total_count q S).symm)) (pos S hs)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- The best possible gain is bounded by individual swap gains measured
    at the incumbent. The sum is over ordered label pairs.
    See `thm:gap`. -/
theorem gap (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    4 * (cut w p - cut w q) ≤ (n : ℝ) * ∑ i, ∑ j, g i j := by
  rw [cost_difference h hp hq, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (energy_bound p q pos) (by norm_num)) ?_
  simp only [Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair_bound h lam hp bound (nn i j)

/-- Swap stability implies global optimality on the hierarchy.
    See `cor:stable`. -/
theorem stable (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n)
    (local_min : ∀ u v, cut w p ≤ cut w (exchange p u v))
    (q : V → B) (hq : Balanced q n) :
    cut w p ≤ cut w q := by
  have bd : Bounds w p (fun _ _ => 0) := fun u v => sub_nonpos.mpr (local_min u v)
  have le := gap h lam pos hp hq (fun _ _ => le_refl _) bd
  simp only [sum_const_zero, mul_zero] at le
  linarith

end BalancedExchange
