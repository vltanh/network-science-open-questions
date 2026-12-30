module

public import SparseColours.SamplingDefs
public import SparseColours.BudgetStability

/-! Summing the interpolation identities over all prefixes of a finite horizon. -/

@[expose] public section
open Finset
noncomputable section

namespace SparseColours.RepeatMean

variable {L m : ℕ} {N U : ℝ} {f g e ε : ℕ → ℝ} {S : ℕ → ℕ → ℝ}

/-- Weighted survival probabilities along one diagonal of the interpolation. -/
private def diagonal (S : ℕ → ℕ → ℝ) (m : ℕ) :=
  ∑ k ∈ range (m+1), (k:ℝ) * S k (m-k)

private lemma next_diagonal (S : ℕ → ℕ → ℝ) (m : ℕ) :
    diagonal S (m+1) = ∑ k ∈ range (m+1), ((k:ℝ)+1) * S (k+1) (m-k) := by
  rw [diagonal, sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.cast_succ, Nat.cast_zero, zero_mul, add_zero]

private def repeatLoss (N : ℝ) (S : ℕ → ℕ → ℝ) (k d : ℕ) :=
  (k:ℝ) * (S k d - S (k+1) d) - N * (S k (d+1) - S (k+1) d)

private def lossSum (N : ℝ) (S : ℕ → ℕ → ℝ) (m : ℕ) :=
  ∑ k ∈ range (m+1), repeatLoss N S k (m-k)

private lemma one_diagonal (N : ℝ) (hm : m < L)
    (hf : ∀ i, i ≤ L → S 0 i = f i) (hg : ∀ i, i ≤ L → S i 0 = g i)
    (hmix : ∀ k d, k+d ≤ L → |S k d - g (k+d)| ≤ ε (k+d)) :
    |N * (f (m+1) - g (m+1)) - ((m:ℝ)+1)*g (m+1) +
      (diagonal S (m+1) - diagonal S m) + lossSum N S m| ≤
      ((m:ℝ)+1) * ε (m+1) := by
  let F := fun i => S i (m+1-i)
  let X := fun k => N * (F k - F (k+1)) - g (m+1) +
    (((k:ℝ)+1) * S (k+1) (m-k) - k * S k (m-k))
  have hsum : (∑ k ∈ range (m+1), X k) = N * (f (m+1) - g (m+1)) -
      ((m:ℝ)+1) * g (m+1) + (diagonal S (m+1) - diagonal S m) := by
    unfold X
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_sub',
      sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,sum_sub_distrib,next_diagonal]
    simp only [F,Nat.sub_zero,Nat.sub_self,hf _ hm,hg _ hm,diagonal]
  rw [← hsum,lossSum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ (ε (m+1)) ?_)
    (by rw [card_range,nsmul_eq_mul,Nat.cast_succ])
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have a := hmix (k+1) (m-k) (by omega)
  rw [show k+1+(m-k)=m+1 by omega] at a
  have hX : X k + repeatLoss N S k (m-k) = S (k+1) (m-k) - g (m+1) := by
    unfold X F repeatLoss
    rw [show m+1-k=m-k+1 by omega, Nat.add_sub_add_right]
    ring
  rw [hX]
  exact a

private lemma diagonal_bound (hL : ∀ k d, k+d = L → |S k d| ≤ U) :
    |diagonal S L| ≤ (L:ℝ)^2 * U := by
  rw [diagonal,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sq,mul_assoc]
  refine le_trans (sum_le_card_nsmul _ _ ((L:ℝ)*U) ?_) ?_
  · intro k hk
    have h : k+1 ≤ L := mem_range.mp hk
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul (Nat.cast_le.mpr h) (hL _ _ (by omega)) (abs_nonneg _) (by positivity)
  · rw [card_range,nsmul_eq_mul]

private lemma sum_bound (he : ∀ m, 0 ≤ e m)
    (hstep : ∀ k d, k+d < L →
      0 ≤ repeatLoss N S k d ∧ repeatLoss N S k d ≤ e (k+d)) :
    0 ≤ ∑ m ∈ range L, lossSum N S m ∧
    (∑ m ∈ range L, lossSum N S m) ≤ L * ∑ m ∈ range L, e m := by
  have h (m : ℕ) (hm : m ∈ range L) (k : ℕ) (hk : k ∈ range (m+1)) :
      0 ≤ repeatLoss N S k (m-k) ∧ repeatLoss N S k (m-k) ≤ e m := by
    have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht := mem_range.mp hm
    simpa only [Nat.add_sub_of_le hkm] using hstep k (m-k) (by omega)
  refine ⟨sum_nonneg fun m hm => sum_nonneg fun k hk => (h m hm k hk).1,?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  refine le_trans (sum_le_card_nsmul _ _ (e m) fun k hk => (h m hm k hk).2) ?_
  rw [card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hm)) (he m)

/-- The correction for crossings caused by a repeated pair is nonnegative.
The remaining error depends on the sum of the diagonal discrepancies. -/
lemma balance (L : ℕ) (hε : ∀ m, 0 ≤ ε m) (he : ∀ m, 0 ≤ e m)
    (hf : ∀ i, i ≤ L → S 0 i = f i) (hg : ∀ i, i ≤ L → S i 0 = g i)
    (hmix : ∀ k d, k+d ≤ L → |S k d - g (k+d)| ≤ ε (k+d))
    (hL : ∀ k d, k+d = L → |S k d| ≤ U)
    (hstep : ∀ k d, k+d < L →
      let B := (k:ℝ) * (S k d - S (k+1) d) - N * (S k (d+1) - S (k+1) d)
      0 ≤ B ∧ B ≤ e (k+d)) :
    ∃ H : ℝ, 0 ≤ H ∧ H ≤ L * ∑ m ∈ range L, e m ∧
      |N * ((∑ m ∈ range (L+1), f m) - ∑ m ∈ range (L+1), g m) -
         (∑ m ∈ range (L+1), (m:ℝ)*g m) + H| ≤
        L * (∑ m ∈ range L, ε (m+1)) + (L:ℝ)^2 * U := by
  obtain ⟨h₁,h₂⟩ := sum_bound (N:=N) (S:=S) he hstep
  refine ⟨_,h₁,h₂,?_⟩
  let X := fun m : ℕ => N * (f (m+1) - g (m+1)) - ((m:ℝ)+1)*g (m+1) +
      (diagonal S (m+1) - diagonal S m) + lossSum N S m
  have hX : |∑ m ∈ range L, X m| ≤ (L:ℝ) * ∑ m ∈ range L, ε (m+1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have ht := mem_range.mp hm
    exact (one_diagonal N ht hf hg hmix).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (m:ℝ)+1 ≤ L) (hε _))
  have hz := (hf 0 (Nat.zero_le _)).symm.trans (hg 0 (Nat.zero_le _))
  have hd : diagonal S 0 = 0 := by simp [diagonal]
  have hsum : N * ((∑ m ∈ range (L+1), f m) - ∑ m ∈ range (L+1), g m) -
      (∑ m ∈ range (L+1), (m:ℝ)*g m) + (∑ m ∈ range L, lossSum N S m) =
      (∑ m ∈ range L, X m) - diagonal S L := by
    unfold X
    rw [sum_range_succ' f,sum_range_succ' g,sum_range_succ',sum_add_distrib,
      sum_add_distrib,sum_range_sub,hd,sum_sub_distrib,← mul_sum,sum_sub_distrib,hz]
    simp only [Nat.cast_zero, Nat.cast_succ]
    ring
  rw [hsum]
  exact (abs_sub _ _).trans (add_le_add hX (diagonal_bound hL))

end SparseColours.RepeatMean
