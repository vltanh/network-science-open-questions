module

public import SparseColours.SamplingDefs
public import SparseColours.BudgetStability

/-! Summing the interpolation identities over all prefixes of a finite horizon. -/

@[expose] public section
open Finset
noncomputable section

namespace SparseColours.RepeatMean

variable {L m : ℕ} {N ε : ℝ} {f g e : ℕ → ℝ} {S : ℕ → ℕ → ℝ}

/-- Weighted survival probabilities along one diagonal of the interpolation. -/
private def diagonal (S : ℕ → ℕ → ℝ) (m : ℕ) :=
  ∑ k ∈ range (m+1), (k:ℝ) * S k (m-k)

private lemma next_diagonal (S : ℕ → ℕ → ℝ) (m : ℕ) :
    diagonal S (m+1) = ∑ k ∈ range (m+1), ((k:ℝ)+1) * S (k+1) (m-k) := by
  rw [diagonal, sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.cast_succ, Nat.cast_zero, zero_mul, add_zero]

private lemma one_diagonal (hm : m < L)
    (hf : ∀ i, i ≤ L → S 0 i = f i) (hg : ∀ i, i ≤ L → S i 0 = g i)
    (hmix : ∀ k d, k+d ≤ L → |S k d - g (k+d)| ≤ ε)
    (hstep : ∀ k d, k+d < L →
      |(k:ℝ) * (S k d - S (k+1) d) - N * (S k (d+1) - S (k+1) d)| ≤ e (k+d)) :
    |N * (f (m+1) - g (m+1)) - ((m:ℝ)+1)*g (m+1) +
      (diagonal S (m+1) - diagonal S m)| ≤ ((m:ℝ)+1) * (ε + e m) := by
  let F := fun i => S i (m+1-i)
  let X := fun k => N * (F k - F (k+1)) - g (m+1) +
    (((k:ℝ)+1) * S (k+1) (m-k) - k * S k (m-k))
  have hsum : (∑ k ∈ range (m+1), X k) = N * (f (m+1) - g (m+1)) -
      ((m:ℝ)+1) * g (m+1) + (diagonal S (m+1) - diagonal S m) := by
    unfold X
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_sub',
      sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,sum_sub_distrib,next_diagonal]
    simp only [F,Nat.sub_zero,Nat.sub_self,hf _ hm,hg _ hm,diagonal]
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ (ε + e m) ?_)
    (by rw [card_range,nsmul_eq_mul,Nat.cast_succ])
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have a := hmix (k+1) (m-k) (by omega)
  have b := hstep k (m-k) (by omega)
  rw [show k+1+(m-k)=m+1 by omega] at a
  rw [Nat.add_sub_of_le hkm] at b
  have hX : X k = S (k+1) (m-k) - g (m+1) -
      (k * (S k (m-k) - S (k+1) (m-k)) -
        N * (S k (m-k+1) - S (k+1) (m-k))) := by
    unfold X F
    rw [show m+1-k=m-k+1 by omega, Nat.add_sub_add_right]
    ring
  rw [hX]
  exact (abs_sub _ _).trans (add_le_add a b)

private lemma diagonal_bound
    (hmix : ∀ k d, k+d ≤ L → |S k d - g (k+d)| ≤ ε) :
    |diagonal S L| ≤ (L:ℝ)^2 * (ε + |g L|) := by
  rw [diagonal,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sq,mul_assoc]
  refine le_trans (sum_le_card_nsmul _ _ ((L:ℝ)*(ε+|g L|)) ?_) ?_
  · intro k hk
    have h : k+1 ≤ L := mem_range.mp hk
    have hb := hmix (k+1) (L-(k+1)) (by omega)
    rw [Nat.add_sub_of_le h] at hb
    rw [abs_mul,Nat.abs_cast]
    have ht := abs_sub_le (S (k+1) (L-(k+1))) (g L) 0
    simp only [sub_zero] at ht
    exact mul_le_mul (Nat.cast_le.mpr h)
      (ht.trans (add_le_add hb le_rfl)) (abs_nonneg _) (by positivity)
  · rw [card_range,nsmul_eq_mul]

/-- Summing the weighted differences leaves one boundary diagonal. The error
for repeated pairs at time m is counted once per possible prefix length. -/
lemma balance (L : ℕ) (hε : 0 ≤ ε) (he : ∀ m, 0 ≤ e m)
    (hf : ∀ i, i ≤ L → S 0 i = f i) (hg : ∀ i, i ≤ L → S i 0 = g i)
    (hmix : ∀ k d, k+d ≤ L → |S k d - g (k+d)| ≤ ε)
    (hstep : ∀ k d, k+d < L →
      |(k:ℝ) * (S k d - S (k+1) d) - N * (S k (d+1) - S (k+1) d)| ≤ e (k+d)) :
    |N * ((∑ m ∈ range (L+1), f m) - ∑ m ∈ range (L+1), g m) -
       ∑ m ∈ range (L+1), (m:ℝ)*g m| ≤
      (L:ℝ)^2 * (2*ε + |g L|) + L * ∑ m ∈ range L, e m := by
  let X := fun m : ℕ => N * (f (m+1) - g (m+1)) - ((m:ℝ)+1)*g (m+1) +
      (diagonal S (m+1) - diagonal S m)
  have hX : |∑ m ∈ range L, X m| ≤ (L:ℝ) * ∑ m ∈ range L, (ε + e m) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have ht := mem_range.mp hm
    exact (one_diagonal ht hf hg hmix hstep).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (m:ℝ)+1 ≤ L) (add_nonneg hε (he m)))
  have hz := (hf 0 (Nat.zero_le _)).symm.trans (hg 0 (Nat.zero_le _))
  have hd : diagonal S 0 = 0 := by simp [diagonal]
  have hsum : N * ((∑ m ∈ range (L+1), f m) - ∑ m ∈ range (L+1), g m) -
      (∑ m ∈ range (L+1), (m:ℝ)*g m) = (∑ m ∈ range L, X m) - diagonal S L := by
    unfold X
    rw [sum_range_succ' f,sum_range_succ' g,sum_range_succ',sum_add_distrib,
      sum_range_sub,hd,sum_sub_distrib,← mul_sum,sum_sub_distrib,hz]
    simp only [Nat.cast_zero, Nat.cast_succ]
    ring
  rw [hsum]
  refine (abs_sub _ _).trans ((add_le_add hX (diagonal_bound hmix)).trans_eq ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

end SparseColours.RepeatMean
