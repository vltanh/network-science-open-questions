module

public import MayerRatios.Growth

/-! From the balanced-cut inequality to a small deficit rate on a prescribed scale. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {v : ℕ → ℝ} {n K : ℕ}

private theorem central_product
    (pos : ∀ j, 0 < v j) (hn : 2 ≤ n)
    (cut : v n ≤ ∑ i ∈ splitSizes n, ((n : ℝ) - i + 1) * v i * v (n - i)) :
    ∃ i ∈ splitSizes n, v n ≤ ((n : ℝ) + 1)^2 * (v i * v (n - i)) := by
  have hn' : (splitSizes n).Nonempty := by
    refine ⟨(n + 2) / 3, ?_⟩
    simp only [splitSizes, Finset.mem_Icc]
    omega
  obtain ⟨i, hi, hh⟩ := (splitSizes n).exists_max_image (fun i => v i * v (n - i)) hn'
  refine ⟨i, hi, cut.trans ?_⟩
  have hw : ∀ j ∈ splitSizes n, ((n : ℝ) - j + 1) * v j * v (n - j) ≤
      ((n : ℝ) + 1) * (v i * v (n - i)) := by
    intro j hj
    rw [mul_assoc]
    exact mul_le_mul (by simp) (hh j hj) (mul_pos (pos _) (pos _)).le (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ hw).trans ?_
  rw [nsmul_eq_mul, sq, mul_assoc]
  have hcard : (splitSizes n).card ≤ n + 1 := by
    unfold splitSizes
    rw [Nat.card_Icc]
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (mul_nonneg (by positivity) (mul_pos (pos _) (pos _)).le)

theorem descend
    (pos : ∀ j, 0 < v j) (hn : 2 ≤ n)
    (cut : v n ≤ ∑ i ∈ splitSizes n, ((n : ℝ) - i + 1) * v i * v (n - i)) :
    ∃ i ∈ splitSizes n, rate v i ≤ rate v n + 2 * Real.log (n + 1 : ℝ) / n := by
  obtain ⟨i, hi, hp⟩ := central_product pos hn cut
  have hs := Real.log_le_log (pos n) hp
  rw [Real.log_mul (by positivity) (mul_pos (pos _) (pos _)).ne', Real.log_pow,
    Real.log_mul (pos _).ne' (pos _).ne'] at hs
  norm_num at hs
  have hi' := hi
  simp only [splitSizes, Finset.mem_Icc] at hi'
  have hi₀ : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hi₁ : 0 < (↑(n - i) : ℝ) := by exact_mod_cast (show 0 < n - i by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi₂ : n - i ∈ splitSizes n := by
    simp only [splitSizes, Finset.mem_Icc]
    omega
  by_contra! h
  have h₁ := (lt_div_iff₀ hi₀).mp (h i hi)
  have h₂ := (lt_div_iff₀ hi₁).mp (h (n - i) hi₂)
  have h₃ := add_lt_add h₁ h₂
  rw [← mul_add, Nat.cast_sub (by omega : i ≤ n), show (i : ℝ) + (n - i) = n by ring,
    rate, ← add_div, div_mul_cancel₀ _ hn₀.ne'] at h₃
  linarith

private theorem allowance_mono {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    (6 * Real.log (y + 1) + 5) / y ≤ (6 * Real.log (x + 1) + 5) / x := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hq := Real.log_le_sub_one_of_pos (show 0 < (y + 1) / (x + 1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hq
  have hq' : (y + 1) / (x + 1) ≤ y / x := by
    rw [div_le_div_iff₀ (by positivity) hx']
    nlinarith
  have hz : (Real.log (y + 1) - Real.log (x + 1) + 1) * x ≤ y :=
    (le_div_iff₀ hx').mp (by linarith)
  have hl : 1 / 2 ≤ Real.log (x + 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith [Real.log_le_log (show 0 < (2 : ℝ) by norm_num) (show 2 ≤ x + 1 by linarith)]
  rw [div_le_div_iff₀ hy' hx']
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hy)]

private theorem allowance_step {i : ℕ} (hi : 1 ≤ i) (hu : 3 * i ≤ 2 * n) :
    allowance n ≤ (4 * Real.log (i + 1 : ℝ) + 5) / i := by
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have hm : 3 * (i : ℝ) ≤ 2 * n := by exact_mod_cast hu
  refine (allowance_mono (x := 3 / 2 * i) (by linarith) (by linarith : 3 / 2 * (i : ℝ) ≤ n)).trans ?_
  have hl : Real.log (3 / 2) ≤ 5 / 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 12 by norm_num)]
  have hp := Real.log_le_log (show 0 < 3 / 2 * (i : ℝ) + 1 by positivity)
    (show 3 / 2 * (i : ℝ) + 1 ≤ (3 / 2) * (i + 1) by linarith)
  rw [Real.log_mul (by positivity) (by positivity)] at hp
  have hi₀ : 0 < (i : ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) hi₀]
  nlinarith [mul_le_mul_of_nonneg_right hp hi₀.le, mul_le_mul_of_nonneg_right hl hi₀.le]

private theorem follow_branch
    (pos : ∀ j, 0 < v j)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hK : 1 ≤ K) (hn : K < n) :
    ∃ j ∈ Finset.Icc (K / 3 + 1) K,
      rate v j ≤ rate v n + allowance K - (4 * Real.log (n + 1 : ℝ) + 5) / n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨i, hi, hr⟩ := descend pos (by omega : 2 ≤ n) (cut n (by omega))
    simp only [splitSizes, Finset.mem_Icc] at hi
    have ha : allowance n = 2 * Real.log (n + 1 : ℝ) / n +
        (4 * Real.log (n + 1 : ℝ) + 5) / n := by
      unfold allowance
      rw [← add_div]
      ring
    by_cases hm : i ≤ K
    · have hu : allowance n ≤ allowance K :=
        allowance_mono (by exact_mod_cast hK) (by exact_mod_cast hn.le)
      refine ⟨i, Finset.mem_Icc.mpr (by omega), ?_⟩
      linarith
    · obtain ⟨j, hj, hj'⟩ := ih i (by omega) (by omega)
      refine ⟨j, hj, ?_⟩
      linarith [allowance_step (n := n) (i := i) (by omega) (by omega)]

/-- The finite deficit bound gives upper and lower exponential rates in
terms of the same interval of small sizes. -/
theorem scale_bound
    (pos : ∀ j, 0 < v j) (cap : ∀ j, v j ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hK : 1 ≤ K) :
    ∃ j : ℕ, K < 3 * j ∧ j ≤ K ∧ 0 ≤ rate v j ∧ rate v j ≤ allowance K := by
  have hset : (Finset.Icc (K / 3 + 1) K).Nonempty :=
    ⟨K, Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (rate v) hset
  rw [Finset.mem_Icc] at hj
  refine ⟨j, by omega, hj.2, ?_, ?_⟩
  · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (pos j).le (cap j))) (by positivity)
  by_contra! h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((slow_rate pos cap split sharp).eventually
    (gt_mem_nhds (sub_pos.mpr h)))
  let n := N + K + 1
  have hn₁ : K < n := by unfold n; omega
  have hn₂ : N ≤ n := by unfold n; omega
  obtain ⟨i, hi, hir⟩ := follow_branch pos cut hK hn₁
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by simp)
  have hp : 0 ≤ (4 * Real.log (n + 1 : ℝ) + 5) / n := by positivity
  have hlt : rate v n < rate v j - allowance K := hN n hn₂
  linarith [hmin i hi]

/-- The accumulated loss when descending and then filling the remainder. -/
theorem log_square_loss
    (pos : ∀ j, 0 < v j) (cap : ∀ j, v j ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n)
    (cut : ∀ m : ℕ, 2 ≤ m →
      v m ≤ ∑ i ∈ splitSizes m, ((m : ℝ) - i + 1) * v i * v (m - i))
    (hn : 1 ≤ n) :
    -Real.log (v n) ≤
    (1 + Real.log n / Real.log (3 / 2)) * (6 * Real.log (n + 1 : ℝ) + 5) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨j, hlo, hhi, _, hr⟩ := scale_bound pos cap split sharp cut hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : 0 < (n : ℝ) := by linarith
    have hj : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by simp)
    have hdiv := Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)
    have hpos := div_nonneg (Real.log_nonneg hn') hdiv.le
    have hw : -Real.log (v j) ≤ 6 * Real.log (n + 1 : ℝ) + 5 := by
      refine ((div_le_iff₀ hj).mp hr).trans ?_
      calc
        allowance n * j ≤ allowance n * n := mul_le_mul_of_nonneg_left
          (by exact_mod_cast hhi) (by unfold allowance; positivity)
        _ = _ := div_mul_cancel₀ _ hn₀.ne'
    by_cases he : j = n
    · subst j
      exact hw.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have hj' : 1 ≤ n - j := by omega
    have hj₁ : 1 ≤ (↑(n - j) : ℝ) := by exact_mod_cast hj'
    have hj₂ : 0 < (↑(n - j) : ℝ) := by linarith
    have hr₁ : 1 + Real.log (↑(n - j)) / Real.log (3 / 2) ≤
        Real.log n / Real.log (3 / 2) := by
      have hlt := Real.log_le_log (mul_pos (show (0 : ℝ) < 3 / 2 by norm_num) hj₂)
        (show 3 / 2 * (↑(n - j) : ℝ) ≤ n by
          rw [Nat.cast_sub hhi]
          linarith [show (n : ℝ) < 3 * j by exact_mod_cast hlo])
      rw [Real.log_mul (by norm_num) hj₂.ne'] at hlt
      field_simp
      linarith
    have hr₂ := Real.log_le_log (show 0 < (↑(n - j) : ℝ) + 1 by positivity)
      (show (↑(n - j) : ℝ) + 1 ≤ n + 1 by rw [Nat.cast_sub hhi]; linarith)
    have hr₃ := (ih (n - j) (by omega) hj').trans
      (mul_le_mul hr₁ (show 6 * Real.log (↑(n - j) + 1 : ℝ) + 5 ≤
        6 * Real.log (n + 1 : ℝ) + 5 by linarith)
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ ↑(n - j) + 1 by simp); positivity) hpos)
    have hs := Real.log_le_log (mul_pos (pos j) (pos (n - j))) (split j (n - j))
    rw [Nat.add_sub_of_le hhi, Real.log_mul (pos _).ne' (pos _).ne'] at hs
    linarith

end

end MayerRatios
