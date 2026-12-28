module

public import DirectTraces.Basis

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace DirectTraces

private theorem pointInj {d : ℕ} {n : ℕ → ℝ} (hg : Grid d n) :
    Set.InjOn (point n) (insert 0 (nodes d) : Finset ℕ) := by
  have hzero (i : ℕ) (hi : i ∈ nodes d) : point n i ≠ 0 := by
    simp [point, (nodeBounds hi).1.ne', (hg.1 i hi).ne']
  intro i hi j hj h
  rcases mem_insert.mp hi with rfl | hi
  · rcases mem_insert.mp hj with rfl | hj
    · rfl
    · exact False.elim (hzero j hj h.symm)
  · rcases mem_insert.mp hj with rfl | hj
    · exact False.elim (hzero i hi h)
    · simp [point, (nodeBounds hi).1.ne', (nodeBounds hj).1.ne'] at h
      exact hg.2.1 hi hj h

private theorem interpolate {d : ℕ} {n : ℕ → ℝ} (hg : Grid d n)
    (P : Polynomial ℂ) (M : ℝ) (z : ℂ) (hp : P.natDegree ≤ d)
    (h : ∀ i ∈ insert 0 (nodes d), ‖P.eval (point n i)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) : ‖P.eval z‖ ≤ 3 * Real.exp 1 * M := by
  let s := insert 0 (nodes d)
  have hl : P.degree < s.card := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    unfold s
    rw [card_insert_of_notMem (zeroOutside d), nodesCard]
    exact_mod_cast Nat.lt_succ_of_le hp
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (mem_insert_self ..))
  have hL := Lagrange.eq_interpolate (pointInj hg) hl
  rw [Lagrange.interpolate_apply] at hL
  rw [hL, Polynomial.eval_finsetSum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (basisBound _ _ _ hg hz) hM)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [Polynomial.eval_C_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

/-- Reciprocal samples on either parity control the cubic disk. See `thm:cubic`. -/
theorem cubic (d b : ℕ) (P : Polynomial ℂ) (M : ℝ) (z : ℂ)
    (hb : b ≤ 1) (hp : P.natDegree ≤ d) (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) : ‖P.eval z‖ ≤ 3 * Real.exp 1 * M := by
  apply interpolate (grid d b hb) P M z hp _ hz
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact h₀
  · obtain ⟨h₁,h₂,_⟩ := (spacing d b hb).1 i hi
    simpa [point, (nodeBounds hi).1.ne'] using hs (sample d b i) h₁ h₂

private theorem denominator (I : Finset ℕ) (w : ℕ → ℂ) :
    1 - ∑ i ∈ I, ‖w i‖ ≤ ‖∏ i ∈ I, (1 - w i)‖ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, norm_mul]
    by_cases hs : 1 - ∑ j ∈ s, ‖w j‖ ≤ 0
    · apply le_trans _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith [norm_nonneg (w i)]
    have hw := norm_sub_norm_le (1:ℂ) (w i)
    rw [norm_one] at hw
    apply le_trans _ (mul_le_mul hw ih (le_of_not_ge hs) (norm_nonneg _))
    have hs' : 0 ≤ ∑ j ∈ s, ‖w j‖ := sum_nonneg (fun _ _ => norm_nonneg _)
    nlinarith [norm_nonneg (w i)]

/-- The disk bound with controlled product denominators. See `cor:rational`. -/
theorem rational (d b : ℕ) (P : Polynomial ℂ) (M : ℝ) (z : ℂ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hb : b ≤ 1) (hp : P.natDegree ≤ d)
    (h₀ : ‖P.eval 0‖ ≤ M)
    (hs : ∀ m : ℕ, 32*d ≤ m → m % 2 = b → ‖P.eval ((m:ℂ)⁻¹)‖ ≤ M)
    (hz : ‖z‖ * (72*(d:ℝ)^3) ≤ 1) (ht : ∑ j ∈ I, ‖a j * z‖ ≤ 1/2) :
    1/2 ≤ ‖∏ j ∈ I, (1 - a j * z)‖ ∧
    ‖P.eval z / ∏ j ∈ I, (1 - a j * z)‖ ≤ 6 * Real.exp 1 * M := by
  have hu : 1/2 ≤ ‖∏ j ∈ I, (1 - a j * z)‖ := by
    apply le_trans _ (denominator I (fun j => a j*z))
    linarith
  refine ⟨hu, ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans h₀
  rw [norm_div]
  apply le_trans (div_le_div₀ (by positivity) (cubic d b P M z hb hp h₀ hs hz) (by norm_num) hu)
  exact le_of_eq (by ring)

end DirectTraces
