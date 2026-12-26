module

public import UnlabelledBlocks.Protected

/-! Bounds for fixed subdivisions and the contribution from one transposed pair. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {k t b : ℕ}

/-- Replace each common chain length by the total on its orbit. This embeds
the assignments into the weak compositions on the set of orbits. -/
theorem chain_compositions (w : Fin (k+1) → ℕ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    #(chainAssignments w t) ≤ (k+t).choose t := by
  let f := fun a : Fin (k+1) → Fin (t+1) =>
    Finsupp.equivFunOnFinite.symm fun i => w i * (a i).val
  have h : #(chainAssignments w t) ≤ #((univ : Finset (Fin (k+1))).finsuppAntidiag t) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro a ha
      refine mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩
      simpa only [f, Finsupp.equivFunOnFinite_symm_apply_apply] using (mem_filter.mp ha).2
    · intro a _ d _ he
      have eq := Finsupp.equivFunOnFinite.symm.injective he
      funext i
      exact Fin.ext (Nat.mul_left_cancel (hw i) (congrFun eq i))
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
    show k + 1 + t - 1 = k + t by omega] at h
  exact h

private theorem composition_loss (k t b : ℕ) {ρ : ℝ}
    (hr : 0 ≤ ρ) (hk : ((k+b : ℕ) : ℝ) ≤ ((t : ℝ)+1) * ρ) :
    ((k+t).choose t : ℝ) ≤ (k+t+b).choose t * ρ ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : ((k+t+b).choose t : ℝ) ≤ (k+t+b+1).choose t * ρ := by
      let a := k+t+b
      have hpos : 0 < ((a+1 : ℕ) : ℝ) := by positivity
      apply le_of_mul_le_mul_right _ hpos
      have hh : (a.choose t : ℝ) * ↑(a+1) =
          (a+1).choose t * ((a+1-t : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_mul_succ_eq a t)
      rw [hh, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show a + 1 - t = k + b.succ by omega, mul_comm ρ]
      refine hk.trans (mul_le_mul_of_nonneg_right ?_ hr)
      exact_mod_cast (show t+1 ≤ a+1 by omega)
    have hk' : ((k+b : ℕ) : ℝ) ≤ ((t : ℝ)+1) * ρ :=
      le_trans (by exact_mod_cast (show k+b ≤ k+b.succ by omega)) hk
    apply (ih hk').trans
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep (pow_nonneg hr b)

/-- For k+1 edge orbits and k+1+b edges the b lost variables each cost
at most ρ relative to the unrestricted composition count. -/
theorem chain_deficit (w : Fin (k+1) → ℕ) (hw : ∀ i, 0 < w i)
    (hb : ∑ i, w i = k + 1 + b) {ρ : ℝ} (hr : 0 ≤ ρ)
    (hk : ((k+b : ℕ) : ℝ) ≤ ((t : ℝ)+1) * ρ) :
    (#(chainAssignments w t) : ℝ) ≤ (((∑ i, w i) + t - 1).choose t : ℝ) * ρ ^ b := by
  rw [hb,
    show k+1+b+t-1 = k+t+b by omega]
  exact le_trans (by exact_mod_cast chain_compositions w hw t)
    (composition_loss k t b hr hk)

private theorem parity_partition (k t : ℕ) :
    equalChainSum k (t+1) + equalChainSum k t =
      (t+1+k+1).choose (k+1) := by
  rw [← Nat.sum_range_add_choose]
  unfold equalChainSum
  rw [sum_range_succ, sum_range_succ (fun i => (i+k).choose k) (t+1),
    Nat.sub_self, ite_eq_left (by simp : Even 0), add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show t+1-i = t-i+1 by omega]
  by_cases h : Even (t-i) <;> simp [Nat.even_add_one, h]

/-- Even decrements give half of the hockey-stick sum with a one-sided
error bounded by half the largest summand. -/
theorem equal_chain_error (k t : ℕ) :
    (t+k+1).choose (k+1) ≤ 2 * equalChainSum k t ∧
    2 * equalChainSum k t ≤ (t+k+1).choose (k+1) + (t+k).choose k := by
  induction t with
  | zero => simp [equalChainSum]
  | succ t ih =>
    have hp := parity_partition k t
    have hnext : (t+1+k+1).choose (k+1) =
        (t+1+k).choose k + (t+k+1).choose (k+1) := by
      rw [Nat.choose_succ_succ, show t+1+k = t+k+1 by omega]
    have hinc := Nat.choose_le_choose k (show t+k ≤ t+1+k by omega)
    omega

/-- Normalization by the all-singleton count with k+3 edges. -/
theorem equal_chain_window (k t : ℕ) :
    (t+k+2).choose (k+2) * (k+2) ≤ (t+k+2) * (2 * equalChainSum k t) ∧
    (t+k+2) * (2 * equalChainSum k t) ≤
      (t+k+2).choose (k+2) * (k+2) + (t+k+2) * (t+k).choose k := by
  have h := equal_chain_error k t
  have he : (t+k+2).choose (k+2) * (k+2) =
      (t+k+2) * (t+k+1).choose (k+1) := (Nat.add_one_mul_choose_eq (t+k+1) (k+1)).symm
  rw [he, ← mul_add]
  exact ⟨Nat.mul_le_mul_left _ h.1, Nat.mul_le_mul_left _ h.2⟩

end

end UnlabelledBlocks
