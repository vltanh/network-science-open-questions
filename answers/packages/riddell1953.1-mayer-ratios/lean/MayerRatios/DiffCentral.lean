module

public import MayerRatios.DiffCentralBudget

@[expose] public section

namespace MayerRatios.Difference

open Central

private lemma combine {A B h w : ℝ} (hB : 0 < B) (hh : 0 < h) (hu : h ≤ 1/524288)
    (hw : 0 ≤ w) (i : ℕ) :
    budget i * h * (A * h^i * w) + budget i * h^2 * (B * h^(i-1) * w) ≤
      budget i * (A+B) * h^(i+1) * w := by
  have he : h^2 * h^(i-1) ≤ h^(i+1) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hh.le (by linarith only [hu]) (by omega)
  have hc := budget_pos i
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ budget i * B * w by positivity)
  rw [pow_succ h i] at hb ⊢
  linarith only [hb]

/-- The binomial recurrence propagates a bound on the central range to every fixed order. -/
theorem local_bound (l : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t h : ℝ, 1 ≤ t → t ≤ 65536 → 0 < h → h ≤ 1/524288 →
      ∀ n : ℕ, 1 ≤ h^2*n → ∀ k m : ℕ, central t h n (k,m) →
        |difference l (weight t k m) n| ≤ A * h^l * weight t k m n := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero =>
      refine ⟨1,zero_lt_one,?_⟩
      intro t h ht _ _ _ n _ k m _
      simp [difference,abs_of_nonneg (weight_nonneg (zero_le_one.trans ht) k m n)]
    | succ i =>
      obtain ⟨A,hA,ha⟩ := ih i (by omega)
      obtain ⟨B,hB,hb⟩ := ih (i-1) (by omega)
      have hc := budget_pos i
      refine ⟨budget i * (A+B),by positivity,?_⟩
      intro t h ht ht' hh hu n hn k m hkm
      refine (propagate ht ht' hh hu hn hkm i).trans ?_
      have hp := ha t h ht ht' hh hu n hn k m hkm
      have hq := hb t h ht ht' hh hu n hn k m hkm
      exact (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left hq (by positivity))).trans
        (combine hB hh hu (weight_nonneg (zero_le_one.trans ht) k m n) i)

end MayerRatios.Difference
