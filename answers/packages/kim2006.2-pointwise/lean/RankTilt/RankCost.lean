module

public import RankTilt.Loads
public import RankTilt.Normalizer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

theorem cost_moments (m : ℕ) :
    (∑ r ∈ range m, harmonicTail m r) = m ∧
    (∑ r ∈ range m, harmonicTail m r ^ 2) ≤ 2*(m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ht (r) (hr : r ∈ range (m+1)) :
        harmonicTail (m+1) r = harmonicTail m r + 1 / ((m:ℝ)+1) := by
      rw [harmonicTail,sum_Ioc_succ_top (Nat.le_of_lt_succ (mem_range.mp hr)),
        Nat.cast_succ]
      rfl
    have hz : harmonicTail m m = 0 := by simp [harmonicTail]
    have h₁ : (∑ r ∈ range (m+1), harmonicTail m r) = m := by
      rw [sum_range_succ,ih.1,hz,add_zero]
    have h₂ : (∑ r ∈ range (m+1), harmonicTail m r ^ 2) ≤ 2 * (m:ℝ) := by
      rw [sum_range_succ,hz,zero_pow (by decide),add_zero]
      exact ih.2
    constructor
    · rw [sum_congr rfl ht,sum_add_distrib,h₁,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
      field_simp
    · rw [sum_congr rfl (fun r hr => congrArg (fun z : ℝ => z^2) (ht r hr))]
      simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum]
      rw [h₁,sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
      field_simp
      nlinarith [(mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (m:ℝ) by positivity))]

theorem cost_partial {m t : ℕ} (ht : t ≤ m) :
    (∑ r ∈ range m, alive t r * harmonicTail m r ^ 2) ≤
      4 * (t:ℝ) * (1 + harmonicTail m t ^ 2) := by
  have hs : (range m).filter (fun r => r < t) = range t := by
    ext r
    simp only [mem_filter,mem_range]
    omega
  unfold alive
  simp only [ite_mul,zero_mul,one_mul,← sum_filter,hs]
  calc
    _ ≤ ∑ r ∈ range t, (2 * harmonicTail t r ^ 2 + 2 * harmonicTail m t ^ 2) := by
      refine sum_le_sum (fun r hr => ?_)
      have he : harmonicTail t r + harmonicTail m t = harmonicTail m r :=
        sum_Ioc_consecutive _ (mem_range.mp hr).le ht
      rw [← he]
      nlinarith [sq_nonneg (harmonicTail t r - harmonicTail m t)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum, sum_const,nsmul_eq_mul,card_range]
      nlinarith [(cost_moments t).2,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg (harmonicTail m t))]

variable {V : Type} {m : ℕ}

theorem rank_cost_sum (π : Fin m ≃ V) (i : V) :
    (∑ t ∈ Ioc 0 m, present π t i / t) = rankCost π i := by
  have hs : (Ioc 0 m).filter (fun t => (π.symm i).val < t) = Ioc (π.symm i).val m := by
    ext t
    simp only [mem_filter,mem_Ioc]
    omega
  simp only [present,alive,ite_div,zero_div,← sum_filter,hs,rankCost,harmonicTail]

theorem present_nonneg (π : Fin m ≃ V) (t : ℕ) (i : V) : 0 ≤ present π t i := by
  unfold present alive
  split <;> norm_num

theorem present_le (π : Fin m ≃ V) (t : ℕ) (i : V) : present π t i ≤ 1 := by
  unfold present alive
  split <;> norm_num

theorem cost_nonneg (π : Fin m ≃ V) (i : V) : 0 ≤ rankCost π i :=
  harmonic_nonneg _ _

theorem cost_top (π : Fin m ≃ V) (i : V) : rankCost π i ≤ harmonicTail m 0 :=
  sum_le_sum_of_subset_of_nonneg (fun _ h => mem_Ioc.mpr
    ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩) (fun _ _ _ => by positivity)

variable [Fintype V]

theorem sum_by_rank (π : Fin m ≃ V) (f : ℕ → ℝ) :
    (∑ i, f (π.symm i).val) = ∑ r ∈ range m, f r := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact π.symm.sum_comp (fun i => f i.val)

theorem present_total (π : Fin m ≃ V) {t : ℕ} (ht : t ≤ m) : (∑ i, present π t i) = t :=
  (sum_by_rank π (alive t)).trans (liveSum ht)

/-- First and second harmonic costs on all labels and on the live labels. -/
theorem rankCosts {V : Type} [Fintype V] {m : ℕ} (π : Fin m ≃ V) (t : ℕ) (ht : t ≤ m) :
    (∑ i, rankCost π i) = m ∧ (∑ i, rankCost π i ^ 2) ≤ 2 * (m:ℝ) ∧
    (∑ i, present π t i * rankCost π i ^ 2) ≤
      4 * (t:ℝ) * (1 + harmonicTail m t ^ 2) := by
  exact ⟨(sum_by_rank π _).trans (cost_moments m).1,
    (sum_by_rank π _).trans_le (cost_moments m).2,
    (sum_by_rank π _).trans_le (cost_partial ht)⟩

end RankTilt
