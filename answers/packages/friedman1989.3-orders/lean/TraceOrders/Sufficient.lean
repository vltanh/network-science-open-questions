module

public import TraceOrders.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

/-- At the threshold one of the two error scales absorbs a coefficient. See `lem:absorb`. -/
theorem absorption (r q i n k : ℕ) (b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) * (q : ℝ)^(r-i) ≤ 1) :
    b^k * (n : ℝ)^(r-i) ≤ max 1 ((n : ℝ)^r / s^k) := by
  let y := (n:ℝ)^r / s^k
  have hy : 0 ≤ y := by unfold y; positivity
  have hh : (b^k * (n : ℝ)^(r-i))^(2*r) ≤ y^(2*(r-i)) := by
    unfold y
    rw [div_pow, le_div_iff₀ (by positivity)]
    have ht := pow_le_one₀ (n := k) (by positivity : 0 ≤ b^(2*r) * (q:ℝ)^(r-i)) h
    have hid : (b^k * (n:ℝ)^(r-i))^(2*r) * (s^k)^(2*(r-i)) =
        (b^(2*r) * (q:ℝ)^(r-i))^k * ((n:ℝ)^r)^(2*(r-i)) := by
      rw [← hq, mul_pow, mul_pow]
      simp only [← pow_mul]
      ring
    rw [hid]
    exact mul_le_of_le_one_left (by positivity) ht
  have hm : 1 ≤ max 1 y := le_max_left _ _
  refine le_of_pow_le_pow_left₀ (show 2*r ≠ 0 by omega) (zero_le_one.trans hm) ?_
  exact hh.trans ((pow_le_pow_left₀ hy (le_max_right _ _) _).trans
    (pow_le_pow_right₀ hm (by omega)))

/-- Pointwise rate bounds imply a uniform aggregate expansion. See `thm:sufficient`. -/
theorem sufficient (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (P : ℕ → Polynomial ℝ) (b : ℕ → ℝ)
    (hr : 0 < r) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (hc : 0 ≤ C) (hT : Taylor r T A C h)
    (hb : ∀ i < r, 0 ≤ b i)
    (hRate : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k - values P i k| ≤ C * (k : ℝ)^h * b i ^ k)
    (hTest : ∀ i < r, b i ^ (2*r) * (q : ℝ)^(r-i) ≤ 1) :
    Fits r s T P := by
  refine ⟨C * (1 + r), h, by positivity, ?_⟩
  intro n k hn hk
  let y := (n:ℝ)^r / s^k
  have hy : 0 ≤ y := by unfold y; positivity
  let L := C*(k:ℝ)^h
  have hL : 0 ≤ L := by unfold L; positivity
  have hdiff : |scaled r A n k - scaled r (values P) n k| ≤
      (r:ℝ) * (L * (1+y)) := by
    unfold scaled
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul (range r) _ (L * (1+y)) ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    intro i hi
    have hri := mem_range.mp hi
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(r-i))]
    refine (mul_le_mul_of_nonneg_right (hRate i hri k hk) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((absorption r q i n k (b i) s hr hri.le (hb i hri) hs hq (hTest i hri)).trans
      (max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left zero_le_one))) hL
  refine (abs_sub_le _ (scaled r A n k) _).trans ?_
  refine (add_le_add (hT n k hn hk) hdiff).trans ?_
  change L + (r:ℝ) * (L * (1+y)) ≤ C * (1+r) * (k:ℝ)^h * (1+y)
  have h0 := mul_nonneg hL hy
  unfold L at *
  nlinarith

end TraceOrders
