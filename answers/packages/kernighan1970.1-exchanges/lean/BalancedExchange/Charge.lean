module

public import BalancedExchange.Pairing

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p : V → B} {i j : B} {u v : V} {n : ℕ} {U W S : Finset V}
  {L : Finset (Finset V)} {c : Finset V → ℝ}

def charge (d r : ℤ) : ℝ :=
  (↑|r| : ℝ) * ((↑|d| : ℝ) - 1)

theorem between_sub {d r t : ℤ} (a : Between d r) (b : Between r t) : Between d (r-t) := by
  unfold Between at *
  omega

theorem charge_drop {d r t : ℤ} (a : Between d r) (b : Between r t)
    (low : -1 ≤ t) (high : t ≤ 1) :
    charge d r - charge d (r - t) = (t : ℝ) * ((d : ℝ) - t) := by
  unfold Between at a b
  unfold charge
  rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with rfl | rfl | rfl
  · rw [abs_of_nonpos (show r ≤ 0 by omega), abs_of_nonpos (show d ≤ 0 by omega),
        abs_of_nonpos (show r - -1 ≤ 0 by omega)]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_sub]
    ring
  · simp
  · rw [abs_of_nonneg (show 0 ≤ r by omega), abs_of_nonneg (show 0 ≤ d by omega),
        abs_of_nonneg (show 0 ≤ r - 1 by omega)]
    simp only [Int.cast_one, Int.cast_sub]
    ring

/-- A pair chosen in the residual sets pays its original swap gain.
    See `lem:drop`. -/
theorem cluster_drop (hu : p u = i) (hv : p v = j) (ne : i ≠ j)
    (uu : u ∈ U) (vv : v ∈ W)
    (a : Between (delta (block p i) (block p j) S) (delta U W S))
    (b : Between (delta U W S) (step u v S)) :
    let d := delta (block p i) (block p j) S
    2 * (charge d (delta U W S) - charge d (delta (U.erase u) (W.erase v) S)) =
      square p S - square (exchange p u v) S := by
  dsimp only
  rw [swap_formula S hu hv ne, residual S uu vv, charge_drop a b]
  · simp only [step, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
    ring
  · unfold step; split_ifs <;> decide
  · unfold step; split_ifs <;> decide

def budget (L : Finset (Finset V)) (c : Finset V → ℝ) (I J U W : Finset V) : ℝ :=
  ∑ S ∈ L, c S * charge (delta I J S) (delta U W S)

theorem budget_drop (L : Finset (Finset V)) (c : Finset V → ℝ)
    (hu : p u = i) (hv : p v = j) (ne : i ≠ j)
    (uu : u ∈ U) (vv : v ∈ W)
    (a : ∀ S ∈ L, Between (delta (block p i) (block p j) S) (delta U W S))
    (b : ∀ S ∈ L, Between (delta U W S) (step u v S)) :
    2 * (budget L c (block p i) (block p j) U W -
         budget L c (block p i) (block p j) (U.erase u) (W.erase v)) =
      energy L c p - energy L c (exchange p u v) := by
  unfold budget energy
  rw [← sum_sub_distrib, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun S hs => ?_
  rw [← mul_sub, mul_left_comm, ← mul_sub, cluster_drop hu hv ne uu vv (a S hs) (b S hs)]

end BalancedExchange
