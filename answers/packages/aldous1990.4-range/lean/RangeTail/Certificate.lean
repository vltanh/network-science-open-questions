module

public import RangeTail.Test

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

/-- A survival deficit beyond the stated losses produces a sparse test with large score. See `thm:certificate`. -/
theorem certificate {V : Type} [Fintype V] (p U B Y : V → ℕ → ℝ) (m : ℕ)
    (a b η c r K : ℝ) (ha : 1 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (he : 0 < η) (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1)
    (h0 : ∀ v, U v 0 = 1) (hU : ∀ v, ∀ i ≤ m, 0 ≤ U v i ∧ U v i ≤ 1)
    (hB : ∀ v, ∀ i < m, U v i ≤ B v i)
    (hY : ∀ v, ∀ i < m, Y v i ≤ U v i - U v (i+1))
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      score (fun v => deviation (p v) (B v) (Y v) η m) w ≤ K)
    (h : (∑ v, U v m) + Fintype.card V * η ^ (a - 1) +
      (∑ v, loss (p v) (U v) (B v) (Y v) m) + r + c * (a * b) * m <
      profile (Fintype.card V) m a b) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧
      r < score (fun v => deviation (p v) (B v) (Y v) η m) (test p b u) := by
  have ha' : 0 ≤ a := le_trans zero_le_one ha
  have hp' (v : V) (i : ℕ) (hi : i < m) : 0 ≤ p v i ∧ a * p v i < 1 :=
    ⟨(hp v i hi).1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hp v i hi).2 ha') hab⟩
  have lower := profile_le p m a b ha' hab hp hm
  have upper := sum_le_sum (s := univ) (fun v _ =>
    survival (p v) (U v) (B v) (Y v) m a η ha he (hp' v) (h0 v) (hU v) (hB v) (hY v))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul] at upper
  refine sparse_test p _ m a b c r K ha' hb hab hc hr hp hM ?_
  unfold score
  linarith only [lower,upper,h]

end RangeTail
