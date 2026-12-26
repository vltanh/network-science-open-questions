module

public import HiddenTips.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace HiddenTips

private theorem initial (F : ℕ → ℕ) (m n a b : ℕ) :
    scaled F m n a b ≡ F n * b^m [MOD a] := by
  rw [scaled, Finset.sum_range_succ']
  simp only [Nat.add_zero, pow_zero, mul_one, Nat.sub_zero]
  conv_rhs => rw [← Nat.zero_add (F n * b^m)]
  apply Nat.ModEq.add _ Nat.ModEq.rfl
  apply Nat.modEq_zero_iff_dvd.mpr
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _) _

theorem recover {F G : ℕ → ℕ} {m n a b : ℕ} (co : Nat.Coprime a b)
    (eq : scaled F m n a b = scaled G m n a b) :
    F n ≡ G n [MOD a] ∧ (F n < a → G n < a → F n = G n) := by
  have hf := initial F m n a b
  rw [eq] at hf
  have h := Nat.ModEq.cancel_right_of_coprime (co.pow_right m)
    (hf.symm.trans (initial G m n a b))
  exact ⟨h, h.eq_of_lt_of_lt⟩

end HiddenTips
