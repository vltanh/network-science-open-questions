module

public import BalanceThresholds.Exact

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E : Type} (N : Network V E ℤˣ) [DecidableEq V]

variable {C : Finset E}

theorem sign_power (a : ℤˣ) (n : ℕ) : a ^ n = a ^ (n % 2) := by
  have sq : a ^ 2 = 1 := by rcases Int.units_eq_one_or a with h | h <;> simp [h]
  calc
    _ = a ^ (n % 2 + 2 * (n / 2)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, sq, one_pow, mul_one]

theorem single_vertex (a : ℤˣ) (v : V) (C : Finset E) :
    (∏ d ∈ C, ((if N.src d = v then a else 1) * (if N.dst d = v then a else 1))) =
      a ^ N.degree C v := by
  rw [prod_mul_distrib, degree, pow_add, ← prod_filter, ← prod_filter, prod_const, prod_const]

/-- Products of endpoint labels cancel exactly on even edge sets.
    See `lem:even`. -/
theorem even_iff [Fintype V] :
    (∀ v, N.degree C v % 2 = 0) ↔ ∀ x : V → ℤˣ, (∏ d ∈ C, (x (N.src d) * x (N.dst d))) = 1 := by
  constructor
  · intro h x
    have cancel (v : V) :
        (∏ d ∈ C, ((if N.src d = v then x v else 1) *
          (if N.dst d = v then x v else 1))) = 1 := by
      rw [N.single_vertex, sign_power, h v, pow_zero]
    have all := prod_eq_one (s := univ) (fun v _ => cancel v)
    rw [prod_comm] at all
    simpa only [prod_mul_distrib, prod_ite_eq, mem_univ, ite_true] using all
  · intro h v
    have eq := h (fun a => if a = v then -1 else 1)
    rw [N.single_vertex, sign_power] at eq
    by_contra wrong
    rw [show N.degree C v % 2 = 1 by omega, pow_one] at eq
    exact (by decide : (-1 : ℤˣ) ≠ 1) eq

variable [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
theorem discrepancy_sign (x : V → ℤˣ) (C : Finset E) :
    (∏ d ∈ C, x (N.src d) * x (N.dst d)) * (∏ d ∈ C, N.gain d) =
      (-1 : ℤˣ) ^ #(C \ N.satisfied x) := by
  classical
  rw [← prod_mul_distrib, ← prod_const]
  rw [show C \ N.satisfied x = C.filter (fun d => d ∉ N.satisfied x) by ext; simp,
    prod_filter]
  refine prod_congr rfl fun d _ => ?_
  have sq : x (N.dst d) * x (N.dst d) = 1 := by
    rcases Int.units_eq_one_or (x (N.dst d)) with h | h <;> simp [h]
  rw [mul_right_comm]
  by_cases good : d ∈ N.satisfied x
  · rw [(N.satisfies _ _).mp good, sq, ite_eq_right (not_not.mpr good)]
  · rw [N.violation good, neg_mul, sq, ite_eq_left good]

end BalanceThresholds.Network
