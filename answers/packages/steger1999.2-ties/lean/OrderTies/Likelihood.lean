module

public import OrderTies.Defs

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace OrderTies

/-- The expected log density under size bias controls the log of the normalizer. See `lem:entropy`. -/
theorem orderEntropy {Ω : Type} [Fintype Ω] (W : Ω → ℝ) (Z : ℝ)
    (hw : ∀ x, 0 < W x) (hz : 0 < Z) (ha : ∑ x, W x = Fintype.card Ω * Z) :
    (∑ x, W x) * Real.log Z ≤ ∑ x, W x * Real.log (W x) := by
  have one (x : Ω) :
      W x * Real.log Z ≤ W x * Real.log (W x) + Z - W x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hz (hw x))
    rw [Real.log_div hz.ne' (hw x).ne'] at h
    have a := mul_le_mul_of_nonneg_left h (hw x).le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hw x).ne', mul_one] at a
    linarith
  rw [sum_mul]
  apply le_trans (sum_le_sum fun i _ => one i)
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ha]
  exact le_of_eq (by ring)

/-- Compare any assignment with the average over all assignments. See `lem:pins`. -/
theorem pinBound {Ω I : Type} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (f : Ω → I) (i : I) (K : ℝ)
    (exchange : ∀ j, ∃ s : Equiv.Perm Ω, (∀ x, f x = i ↔ f (s x) = j) ∧
      ∀ x, f x = i → p x ≤ K * p (s x)) :
    Fintype.card I * fibre p f i ≤ K * ∑ x, p x := by
  classical
  have per (j : I) : fibre p f i ≤ K * fibre p f j := by
    obtain ⟨s,hs,hk⟩ := exchange j
    unfold fibre
    rw [← Equiv.sum_comp s (fun x => if f x = j then p x else 0), mul_sum]
    apply sum_le_sum
    intro x _
    by_cases h : f x = i
    · simpa [h, (hs x).mp h] using hk x h
    · simp [h, mt (hs x).mpr h]
  have total : ∑ j, fibre p f j = ∑ x, p x := by
    unfold fibre
    rw [sum_comm]
    simp
  have a := sum_le_sum (s := univ) (fun j _ => per j)
  rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, total] at a

/-- Sum a marked weight bound over all choices of the times. See `lem:marks`. -/
theorem markSum {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    (charge : (I → T) → ℝ) (cost : I → T → ℝ) (b : I → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hn : ∀ i t, 0 ≤ cost i t)
    (h : ∀ a, charge a ≤ K * ∏ i, cost i (a i))
    (tail : ∀ i, ∑ t, cost i t ≤ b i) :
    ∑ a, charge a ≤ K * ∏ i, b i := by
  calc
    ∑ a, charge a ≤ ∑ a : I → T, K * ∏ i, cost i (a i) :=
      sum_le_sum fun a _ => h a
    _ = K * ∏ i, ∑ t, cost i t := by rw [← mul_sum, Fintype.prod_sum cost]
    _ ≤ K * ∏ i, b i := mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => hn i t) (fun i _ => tail i)) hk

end OrderTies
