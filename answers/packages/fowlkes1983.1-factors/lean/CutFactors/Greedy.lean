module

public import CutFactors.Loss

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

variable {I J : Type} [Fintype I] [Fintype J]

private theorem cut_sum (p : I → ℕ) (i : I) (a : ℕ) (h : a ≤ p i) :
    (∑ x, cut p i a x) + a = ∑ x, p x := by
  have e : ∑ x, (cut p i a x + if x = i then a else 0) = ∑ x, p x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases b : x = i <;> simp [b, cut, Nat.sub_add_cancel h]
  simpa [sum_add_distrib] using e

private theorem vanish (p : I → ℕ) (h : ∑ i, p i = 0) : p = fun _ => 0 := by
  funext i
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ i)

private theorem peak (p : I → ℕ) (h : ∑ i, p i ≠ 0) :
    ∃ i, 0 < p i ∧ ∀ x, p x ≤ p i := by
  obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, _, hi⟩ := exists_max_image _ p ⟨x, hx⟩
  exact ⟨i, lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (hi x hx), fun j => hi j (mem_univ j)⟩

/-- Equal totals suffice for a terminating largest-first coupling. See `lem:exist`. -/
theorem greedy_exists {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (ht : ∑ i, p i = ∑ j, q j) :
    ∃ M, Greedy p q M := by
  generalize hn : ∑ i, p i = n
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases h0 : n = 0
    · rw [vanish p (hn.trans h0), vanish q ((ht.symm.trans hn).trans h0)]
      exact ⟨_, .empty⟩
    obtain ⟨i, hp, hi⟩ := peak p (by omega)
    obtain ⟨j, hq, hj⟩ := peak q (by omega)
    let a := min (p i) (q j)
    have ha : 0 < a := lt_min hp hq
    have h1 := cut_sum p i a (min_le_left _ _)
    have h2 := cut_sum q j a (min_le_right _ _)
    obtain ⟨M, hm⟩ := ih (∑ x, cut p i a x) (by omega)
      (cut p i a) (cut q j a) (by omega) rfl
    exact ⟨_, .step i j hi hj ha hm⟩

private theorem pair_add (x a : ℕ) : pair x + pair a ≤ pair (x + a) := by
  unfold pair
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left x (by omega)) (Nat.mul_le_mul_left a (by omega))

private theorem gain (M : I → J → ℕ) (i : I) (j : J) (a : ℕ) :
    score M + pair a ≤ score (put M i j a) := by
  have e : ∑ x, ∑ y, (pair (M x y) + if x = i then (if y = j then pair a else 0) else 0)
      = score M + pair a := by
    simp [sum_add_distrib, score, pairs]
  rw [← e]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : x = i <;> by_cases hy : y = j <;>
    simp [put, hx, hy, pair_add]

private theorem swap (p : I → ℕ) (q : J → ℕ) (N : ℕ) :
    profile N p q = profile N q p := by
  exact sum_congr rfl fun _ _ => min_comm _ _

/-- Every greedy table has the prescribed margins and captures at least two thirds of the profile. See `thm:greedy`. -/
theorem greedy_bound {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (h : Greedy p q M) :
    row M = p ∧ col M = q ∧ 2 * profile N p q ≤ 3 * score M := by
  induction h with
  | empty => simp [funext_iff, row, col, profile, mass, layer]
  | @step p q M i j hi hj _ _ ih =>
    let a := min (p i) (q j)
    obtain ⟨hr, hc, hb⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · funext x
      have he : row M x = cut p i a x := congrFun hr x
      unfold row at he ⊢
      change ∑ y, put M i j a x y = p x
      have ha : a ≤ p i := min_le_left _ _
      by_cases hx : x = i
      · subst x
        simp [put, sum_add_distrib, he, cut, Nat.sub_add_cancel ha]
      · simpa [cut, put, hx] using he
    · funext y
      have he : col M y = cut q j a y := congrFun hc y
      unfold col at he ⊢
      change ∑ x, put M i j a x y = q y
      have ha : a ≤ q j := min_le_right _ _
      by_cases hy : y = j
      · subst y
        simp [put, sum_add_distrib, he, cut, Nat.sub_add_cancel ha]
      · simpa [cut, put, hy] using he
    · have b : 2 * profile N p q ≤ 3 * pair a +
          2 * profile N (cut p i a) (cut q j a) := by
        rcases le_total (p i) (q j) with h|h
        · rw [show a = p i from min_eq_left h]
          exact profile_step N p q i j hi h
        · rw [show a = q j from min_eq_right h, swap p q, swap (cut p i (q j))]
          exact profile_step N q p j i hj h
      have e := gain M i j a
      unfold a at *
      omega

end CutFactors
