module

public import PacketMix.Interval

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

private lemma lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    hell x y ≤ cost x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hell, cost, Real.sq_sqrt hy.le]
  have hs := Real.sqrt_pos_of_pos hx
  have ht := Real.sqrt_pos_of_pos hy
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne', Real.log_sqrt hy.le, Real.log_sqrt hx.le] at h
  have aux : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    rw [← mul_div_assoc, div_eq_iff hs.ne']
    nlinarith [congrArg (fun t => t * Real.sqrt y) (Real.sq_sqrt hx.le)]
  unfold hell cost
  rw [Real.log_div hx.ne' hy.ne']
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, mul_le_mul_of_nonneg_left h hx.le]

private lemma upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * cost x y ≤ (x-y)^2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [cost, sq]
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have ht := mul_le_mul_of_nonneg_left h (mul_pos hx hy).le
  have he : x * y * (x/y) = x^2 := by field_simp
  unfold cost
  nlinarith

/-- The divergence of a fair exchange is comparable to squared Hellinger distance. See `lem:coin`. -/
theorem swap_cost (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hell x y / 4 ≤ js x y ∧ js x y ≤ hell x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h₀ : x = 0 := by linarith
    have h₁ : y = 0 := by linarith
    simp [h₀, h₁, js, cost, hell]
  let m := (x+y)/2
  have hm : 0 < m := by unfold m; positivity
  change hell x y / 4 ≤ (cost x m + cost y m)/2 ∧
    (cost x m + cost y m)/2 ≤ hell x y
  constructor
  · have h₁ := lower hx hm
    have h₂ := lower hy hm
    unfold hell at *
    nlinarith [sq_nonneg (Real.sqrt x + Real.sqrt y - 2 * Real.sqrt m)]
  · apply le_of_mul_le_mul_left _ hm
    have ha : (x-y)^2 ≤ hell x y * (2*(x+y)) := by
      calc
        _ = hell x y * (Real.sqrt x + Real.sqrt y)^2 := by
          unfold hell
          rw [← mul_pow, show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)
            = x-y by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
            sq_nonneg (Real.sqrt x - Real.sqrt y)]) (sq_nonneg _)
    have h₁ := upper hx hm
    have h₂ := upper hy hm
    unfold m at *
    nlinarith

/-- Aggregating a finite fiber cannot increase squared Hellinger distance. See `lem:project`. -/
theorem projection {V : Type} [Fintype V] (p q : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    hell (∑ i, p i) (∑ i, q i) ≤ ∑ i, hell (p i) (q i) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (q i))
  simp only [Real.sq_sqrt (hp _), Real.sq_sqrt (hq _)] at h
  have h₁ := sum_nonneg (s := univ) (fun i _ => hp i)
  have h₂ := sum_nonneg (s := univ) (fun i _ => hq i)
  have h₃ : (∑ i, Real.sqrt (p i) * Real.sqrt (q i)) ≤
      Real.sqrt (∑ i, p i) * Real.sqrt (∑ i, q i) := by
    have ht := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul h₁] at ht
    exact ht
  unfold hell
  simp only [sub_sq, Real.sq_sqrt h₁, Real.sq_sqrt h₂, Real.sq_sqrt (hp _),
    Real.sq_sqrt (hq _), mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

/-- A pointwise log factor suffices against the uniform measure. See `lem:uniform`. -/
theorem uniform_cost (x n : ℝ) (hn : 1 ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    cost x (1/n) ≤ (9 + 4 * Real.log n) * hell x (1/n) := by
  have hn' : 0 < n := by linarith
  let y := 1 / n
  have hy : 0 < y := by unfold y; positivity
  have h₀ : 0 ≤ hell x y := sq_nonneg _
  have h₁ := Real.log_nonneg hn
  change cost x y ≤ (9 + 4 * Real.log n) * hell x y
  by_cases hl : x ≤ 4*y
  · have ht : Real.sqrt x ≤ 2 * Real.sqrt y := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have hm : (Real.sqrt x + Real.sqrt y)^2 ≤ 9*y := by
      nlinarith [Real.sq_sqrt hy.le, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have hb : (x-y)^2 = hell x y * (Real.sqrt x + Real.sqrt y)^2 := by
      unfold hell
      rw [← mul_pow, show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)
        = x-y by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le]]
    have h₂ := (upper hx hy).trans (hb.le.trans (mul_le_mul_of_nonneg_left hm h₀))
    apply le_trans (b := 9 * hell x y)
    · apply le_of_mul_le_mul_left _ hy
      linarith
    · gcongr
      linarith
  · have hxy : 0 < x := by linarith
    have ht : 2 * Real.sqrt y ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have hb : x ≤ 4 * hell x y := by
      unfold hell
      nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have hu : x/y ≤ n := by
      rw [div_le_iff₀ hy, show n*y = 1 by unfold y; field_simp]
      exact hx'
    have hc := Real.log_le_log (div_pos hxy hy) hu
    unfold cost
    nlinarith [mul_le_mul_of_nonneg_left hc hx, mul_le_mul_of_nonneg_right hb h₁]

end PacketMix
