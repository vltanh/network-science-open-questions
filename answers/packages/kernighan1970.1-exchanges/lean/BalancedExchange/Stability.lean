module

public import BalancedExchange.Occupancy

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {n : ℕ} {g : B → B → ℝ} {w : V → V → ℝ}
  {L : Finset (Finset V)} {a : V → ℝ} {c : Finset V → ℝ}

theorem total_count (p : V → B) (S : Finset V) :
    (∑ i, (↑(#(S ∩ block p i)) : ℤ)) = ↑(#S) := by
  have h (i : B) : S ∩ block p i = S.filter (fun x => p x = i) := by ext; simp [in_block]
  simp_rw [h, ← sum_boole]
  rw [sum_comm]
  simp

def potential (L : Finset (Finset V)) (c : Finset V → ℝ) (X Y : Finset V) : ℝ :=
  ∑ S ∈ L, c S * (↑(pairCost (↑(#(S ∩ X))) (↑(#(S ∩ Y)))) : ℝ)

/-- One weighted pair potential is paid for by at most half a block
    of original swaps. See `lem:pay`. -/
theorem pair_bound {i j : B} (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n) (bound : Bounds w p g) (nn : 0 ≤ g i j) :
    potential L c (block p i) (block p j) ≤ (↑(n / 2 : ℕ) : ℝ) * g i j := by
  by_cases ne : i = j
  · subst j
    simp only [potential, pairCost, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Int.zero_ediv, Int.cast_zero, mul_zero, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) nn
  have bd (u v : V) (ui : p u = i) (vj : p v = j) :
      energy L c p - energy L c (exchange p u v) ≤ g i j := by
    rw [← ui, ← vj, ← cost_difference h hp (balanced_exchange hp u v)]
    exact bound u v
  have dis : Disjoint (block p i) (block p j) := by
    rw [disjoint_left]
    simp only [in_block]
    grind
  obtain ⟨U, us, W, ws, sizes, cap, ok⟩ :=
    half_matching lam dis ((hp i).trans (hp j).symm)
  have le := residual_bound lam bd ne us ws sizes (fun S hs => (ok S hs).sign)
  rw [hp i] at cap
  refine le_trans ?_ (le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) nn))
  rw [potential, budget, Finset.mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ok S hs).pay (pos S hs)

variable [Nonempty B]

theorem energy_bound (p q : V → B) (pos : ∀ S ∈ L, 0 ≤ c S) :
    2 * (energy L c p - energy L c q) ≤
      ∑ i, ∑ j, potential L c (block p i) (block p j) := by
  let x (S : Finset V) (i : B) : ℤ := #(S ∩ block p i)
  let y (S : Finset V) (i : B) : ℤ := #(S ∩ block q i)
  unfold energy
  rw [← sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ L, ∑ i, ∑ j, c S * (↑(pairCost (x S i) (x S j)) : ℝ) := by
      refine sum_le_sum fun S hs => ?_
      rw [← mul_sub, mul_left_comm]
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pos S hs)
      have est := Int.cast_le (R := ℝ) |>.mpr
        (occupancy (x S) (y S) ((total_count p S).trans (total_count q S).symm))
      simpa only [Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, x, y, square] using est
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- The best possible gain is bounded by individual swap gains measured
    at the incumbent. The sum is over ordered label pairs.
    See `thm:gap`. -/
theorem gap (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    2 * (cut w p - cut w q) ≤ (↑(n / 2 : ℕ) : ℝ) * ∑ i, ∑ j, g i j := by
  rw [cost_difference h hp hq]
  refine le_trans (energy_bound p q pos) ?_
  simp only [Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair_bound h lam pos hp bound (nn i j)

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
