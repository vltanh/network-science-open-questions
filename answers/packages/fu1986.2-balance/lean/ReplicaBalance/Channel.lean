module

public import ReplicaBalance.Permutation

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


variable {n m : ℕ}

lemma channel_nonneg (x y : Spin n) : 0 ≤ channel x y := by
  unfold channel
  split <;> positivity

lemma off_balance {s : Spin n} (hs : ¬ balanced s) : ∑ x, channel x s = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  have h : s ∉ targets x := fun ht => hs (Finset.mem_filter.mp ht).2.1
  simp [channel, h]

lemma equal_columns {s t : Spin n} (hs : balanced s) (ht : balanced t) :
    ∑ x, channel x t = ∑ x, channel x s := by
  obtain ⟨e, rfl⟩ := transitive hs ht
  exact (Fintype.sum_equiv (reindex e) _ _ fun x => (reindex_channel e x s).symm).symm

/-- The correction channel sends the uniform law to uniform balance. See `lem:transport`. -/
theorem transport (m : ℕ) :
    (∀ x y : Spin (2*m), 0 ≤ channel x y) ∧
    (∀ x : Spin (2*m), ∑ y, channel x y = 1) ∧
    (∀ y : Spin (2*m), central m * ∑ x, channel x y = if balanced y then 1 else 0) := by
  refine ⟨channel_nonneg, row_sum, ?_⟩
  intro s
  by_cases hs : balanced s
  · have h : (2 : ℝ)^(2*m) = m.centralBinom * ∑ x, channel x s := by
      calc
        _ = ∑ x : Spin (2*m), ∑ y, channel x y := by simp [row_sum]
        _ = ∑ y : Spin (2*m), (if balanced y then (1 : ℝ) else 0) *
              ∑ x, channel x s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : balanced y
          · simp [hy, equal_columns hs hy]
          · simp [hy, off_balance hy]
        _ = _ := by rw [← Finset.sum_mul, Finset.sum_boole, count_balanced]
    simp only [ite_true, hs]
    rw [central, div_mul_eq_mul_div, ← h, div_self (by positivity)]
  · simp [hs, off_balance hs]

lemma channel_transfer (f : Spin (2*m) → ℝ) :
    central m * (∑ x, ∑ y, channel x y * f y) =
      ∑ y, if balanced y then f y else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc, (transport m).2.2 y]
  split <;> simp

lemma balanced_exists (m : ℕ) : ∃ y : Spin (2*m), balanced y := by
  have h := (count_balanced m).symm ▸ Nat.centralBinom_pos m
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h
  exact ⟨y, (mem_filter.mp hy).2⟩

lemma gauge_comm (s t : Spin n) : gauge s t = gauge t s := by
  funext i
  simp only [gauge, Bool.xor_comm]

lemma gauge_assoc (s t x : Spin n) : gauge (gauge s t) x = gauge s (gauge t x) := by
  funext i
  simp only [gauge, Bool.xor_assoc]

lemma gauge_vec (s t : Spin n) (i : Fin n) :
    (vec (gauge s t) i : ℝ) = (vec s i : ℝ) * (vec t i : ℝ) := by
  rw [← turn_vec]
  change ((bit (s i) * vec t i : ℤ) : ℝ) = _
  rw [Int.cast_mul]
  rfl

end ReplicaBalance
