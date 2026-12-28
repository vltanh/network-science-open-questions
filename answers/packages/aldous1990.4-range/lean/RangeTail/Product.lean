module

public import RangeTail.Flow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

lemma Z_next (p : ℕ → ℝ) (i : ℕ) :
    Z p (i+1) = Z p i * (1 - p i) := prod_range_succ _ _

lemma Z_pos (p : ℕ → ℝ) (m : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1) (t : ℕ) (ht : t ≤ m) :
    0 < Z p t := by
  apply prod_pos
  intro i hi
  obtain ⟨h,h'⟩ := hp i ((mem_range.mp hi).trans_le ht)
  exact sub_pos.mpr ((le_mul_of_one_le_left h ha).trans_lt h')

lemma Z_anti (p : ℕ → ℝ) (m : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ m) :
    Z p u ≤ Z p t := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    have hu' := Nat.le_of_succ_le hu
    rw [Z_next]
    exact (mul_le_of_le_one_right (Z_pos p m a ha hp u hu').le
      (sub_le_self _ (hp u hu).1)).trans (ih hu')

/-- Bernoulli's inequality controls the tilted product by the survival product. See `lem:power`. -/
theorem weight_power (p : ℕ → ℝ) (m : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1) :
    0 < weight p a m ∧ weight p a m ≤ (Z p m) ^ a := by
  induction m with
  | zero => simp [weight, Z]
  | succ m ih =>
    have hp' (i) (hi : i < m) := hp i (Nat.lt_succ_of_lt hi)
    obtain ⟨hw,h⟩ := ih hp'
    obtain ⟨hp0,hp1⟩ := hp m (Nat.lt_succ_self _)
    have h1 := sub_pos.mpr ((le_mul_of_one_le_left hp0 ha).trans_lt hp1)
    have h2 : 1 - a * p m ≤ (1 - p m) ^ a := by
      simpa only [mul_neg, sub_eq_add_neg] using
        (one_add_mul_self_le_rpow_one_add (s := -p m) (by linarith) ha)
    rw [show weight p a (m+1) = weight p a m * (1 - a * p m) from prod_range_succ _ _,
      Z_next, Real.mul_rpow (Z_pos p m a ha hp' m le_rfl).le h1.le]
    exact ⟨mul_pos hw (sub_pos.mpr hp1), mul_le_mul h h2 (sub_pos.mpr hp1).le (hw.le.trans h)⟩

end RangeTail
