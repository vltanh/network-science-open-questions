module

public import OrbitCuts.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

/-- A winding bound for projected odd closed walks in `lem:odd`. -/
theorem oddWalk (l n : ℕ) (s w : ℤ) (ho : n % 2 = 1)
    (hs : s % 2 = (n:ℤ) % 2) (hb : -(n:ℤ) ≤ s ∧ s ≤ n)
    (hw : s = w*l) : l ≤ n := by
  have hw0 : w ≠ 0 := by
    intro e
    rw [e, zero_mul] at hw
    omega
  rcases lt_or_gt_of_ne hw0 with hw' | hw'
  · have h : w ≤ -1 := by omega
    have hn := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ l by omega)
    rw [neg_one_mul] at hn
    omega
  · have h : 1 ≤ w := by omega
    have hn := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ l by omega)
    rw [one_mul] at hn
    omega

/-- Remove a common Cartesian walk factor in `lem:cancel`. -/
theorem cancel (a b c : ℕ → ℕ) (hc : c 0 = 1)
    (he : weave a c = weave b c) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e := congrFun he n
    unfold weave at e
    rw [sum_range_succ, sum_range_succ] at e
    have hsum : ∑ i ∈ range n, n.choose i * a i * c (n-i) =
        ∑ i ∈ range n, n.choose i * b i * c (n-i) := by
      apply sum_congr rfl
      intro i hi
      rw [ih _ (mem_range.mp hi)]
    simpa only [hsum, Nat.choose_self, one_mul, Nat.sub_self, hc, mul_one,
      Nat.add_left_cancel_iff] using e

/-- Distinguish adjacent pairs with distinct least odd cycle lengths in `thm:separate`. -/
theorem separate (a b u v c : ℕ → ℕ) (n : ℕ) (hn : n % 2 = 0)
    (ha : 0 < a n) (hb : b 0 = 1) (hc : c 0 = 1)
    (hu : ∀ k ≤ n, k % 2 = 0 → u k = 0)
    (hv : ∀ k ≤ n, k % 2 = 1 → v k = 0) :
    weave (weave a b) c ≠ weave (weave u v) c := by
  intro h
  have pos : 0 < weave a b n := by
    have aux : 0 < n.choose n * a n * b (n-n) := by simpa [hb] using ha
    exact aux.trans_le (single_le_sum (f := fun i => n.choose i * a i * b (n-i))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _)))
  have z : weave u v n = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    by_cases e : i % 2 = 0
    · simp [hu i (by omega) e]
    · simp [hv (n-i) (by omega) (by omega)]
  rw [cancel _ _ _ hc h, z] at pos
  exact Nat.lt_irrefl _ pos

end OrbitCuts
