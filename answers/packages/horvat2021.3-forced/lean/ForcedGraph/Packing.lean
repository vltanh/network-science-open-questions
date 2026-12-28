module

public import ForcedGraph.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ForcedGraph

/-- Reading truncated capacity from a prefix, `lem:capacity`. -/
theorem capacity {I : Type} (U : Finset I) (d : I → ℕ) (j : ℕ) :
    (∑ i ∈ U, min j (d i)) =
      (∑ i ∈ U.filter (fun i => d i ≤ j), d i) +
      (U.card - (U.filter (fun i => d i ≤ j)).card)*j := by
  have hsplit := sum_filter_add_sum_filter_not U (fun i => d i ≤ j) (fun i => min j (d i))
  have hc := card_filter_add_card_filter_not (s := U) (fun i => d i ≤ j)
  rw [← hsplit]
  congr 1
  · apply sum_congr rfl
    exact fun i hi => min_eq_right (mem_filter.mp hi).2
  have hz (i : I) (hi : i ∈ U.filter (fun i => ¬d i ≤ j)) : min j (d i) = j :=
    min_eq_left (le_of_not_ge (mem_filter.mp hi).2)
  rw [sum_eq_card_nsmul hz, smul_eq_mul]
  congr 1
  omega

/-- The ordered addresses of low prefixes, `lem:ordered`. -/
theorem ordered {I : Type} (U : Finset I) (d : I → ℕ)
    (j k : ℕ) (h : j ≤ k) :
    (U.filter (fun i => d i ≤ j)).card ≤ (U.filter (fun i => d i ≤ k)).card := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩

/-- Choice cost for a multiplicity, `lem:bits`. -/
theorem bits (c : ℕ) : Nat.clog 2 (c+1) ≤ c := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    omega

/-- Joint choices within a block, `lem:choices`. -/
theorem choices {I : Type} [Fintype I] (c : I → ℕ) (w : ℕ)
    (h : ∑ i, Nat.clog 2 (c i + 1) ≤ w) :
    Fintype.card ((i : I) → Fin (c i + 1)) ≤ 2^w := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun i _ => Nat.le_pow_clog (by decide : 1 < 2) _)

/-- Weight accounting for a greedy packing, `lem:packing`. -/
theorem packing (w : ℕ) (u : List ℕ) (h : packed w u) :
    u.length*w ≤ 2*u.sum + w := by
  induction u using List.twoStepInduction with
  | nil => simp
  | singleton x => simp
  | cons_cons x y t ih _ =>
    have hy : packed w t := by
      cases t with
      | nil => exact True.intro
      | cons z t => exact h.2.2
    have hi := ih hy
    have hp : w < x + y := h.1
    simp only [List.length_cons, List.sum_cons, add_mul, one_mul]
    omega

/-- Total square root cost along a recursion path, `lem:budget`. -/
theorem budget (m : ℕ → ℝ) (k : ℕ) (hn : ∀ i, 0 ≤ m i)
    (hd : ∀ i < k, 3 * m (i+1) ≤ 2 * m i) :
    (∑ i ∈ range (k+1), Real.sqrt (m i)) ≤ 6 * Real.sqrt (m 0) := by
  have hsum : (∑ i ∈ range (k+1), Real.sqrt (m i)) + 5 * Real.sqrt (m k) ≤
      6 * Real.sqrt (m 0) := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hsq : (6 * Real.sqrt (m (k+1)))^2 ≤ (5 * Real.sqrt (m k))^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hn _), Real.sq_sqrt (hn _)]
        linarith [hd k (Nat.lt_succ_self k), hn k]
      have he : 6 * Real.sqrt (m (k+1)) ≤ 5 * Real.sqrt (m k) := by
        nlinarith [Real.sqrt_nonneg (m k), Real.sqrt_nonneg (m (k+1))]
      rw [sum_range_succ]
      linarith [ih (fun i hi => hd i (by omega))]
  linarith [Real.sqrt_nonneg (m k)]

end ForcedGraph
