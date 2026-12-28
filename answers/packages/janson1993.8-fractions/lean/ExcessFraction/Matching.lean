module

public import ExcessFraction.Fejer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcessFraction


private def mixed {ι : Type} [Fintype ι] (a : Rule ι) (m k : ℕ) :=
  ∑ i, a.w i * (a.x i)^k * test m (a.x i)

private theorem shift {ι : Type} [Fintype ι] (a : Rule ι) (m k : ℕ) :
    mixed a (m+2) k =
      4 * mixed a (m+1) (k+1) - 2 * mixed a (m+1) k - mixed a m k +
      4 * ((m:ℝ)+1)^2 * ∑ i, a.w i * (a.x i)^k := by
  unfold mixed
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [test_rec m _ (a.lo i) (a.hi i), pow_succ]
  ring

/-- The polynomial of order n plus two uses only moments through n. See `lem:matching`. -/
theorem matching {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n) :
    (∑ i, a.w i * test (n+2) (a.x i)) = ∑ i, b.w i * test (n+2) (b.x i) := by
  suffices aux : ∀ m k : ℕ, m+k ≤ n+2 → mixed a m k = mixed b m k by
    simpa [mixed] using aux (n+2) 0 (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hk
    match m with
    | 0 => simp [mixed, test, residual, pair]
    | 1 => simp [mixed, test, residual, pair]
    | m+2 =>
      rw [shift, shift, ih (m+1) (by omega) (k+1) (by omega),
        ih (m+1) (by omega) k (by omega), ih m (by omega) k (by omega), h k (by omega)]

private theorem envelope (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    0 ≤ 1/(1-x) - test m x / (m:ℝ)^2 ∧
    1/(1-x) - test m x / (m:ℝ)^2 ≤
      2*(1/(1-x) - shrink m / (1-shrink m*x)) := by
  have hx' : 0 < 1-x := by linarith
  have hs : 0 < (m:ℝ)^2 := by positivity
  have hd : 0 < 1+(m:ℝ)^2*(1-x) := by positivity
  obtain ⟨h₀,h₁,h₂⟩ := fejer m x hx hu
  have left : 1/(1-x) - test m x / (m:ℝ)^2 = residual m x / ((m:ℝ)^2*(1-x)) := by
    unfold test
    field_simp
    ring
  have aux : shrink m / (1-shrink m*x) = (m:ℝ)^2 / (1+(m:ℝ)^2*(1-x)) := by
    unfold shrink
    rw [show 1 - (m:ℝ)^2/((m:ℝ)^2+1)*x =
      (1+(m:ℝ)^2*(1-x))/((m:ℝ)^2+1) by field_simp; ring]
    field_simp
  rw [left, aux, show 2*(1/(1-x) - (m:ℝ)^2 / (1+(m:ℝ)^2*(1-x))) =
    2/((1+(m:ℝ)^2*(1-x))*(1-x)) by field_simp; ring]
  refine ⟨div_nonneg h₀ (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs' := mul_le_mul_of_nonneg_left h₂ hs.le
  have h : residual m x * (1+(m:ℝ)^2*(1-x)) ≤ 2*(m:ℝ)^2 := by
    linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hx'.le

private theorem sumEnvelope {ι : Type} [Fintype ι] (a : Rule ι) (m : ℕ) (hm : 0 < m) :
    0 ≤ value a 1 - (∑ i, a.w i * test m (a.x i)) / (m:ℝ)^2 ∧
    value a 1 - (∑ i, a.w i * test m (a.x i)) / (m:ℝ)^2 ≤
      2 * (value a 1 - shrink m * value a (shrink m)) := by
  simp only [value, one_mul, sum_div, mul_sum, ← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i _
    have e := mul_nonneg (a.pos i) (envelope m hm _ (a.lo i) (a.hi i)).1
    convert e using 1
    ring
  · apply sum_le_sum
    intro i _
    have e := mul_le_mul_of_nonneg_left (envelope m hm _ (a.lo i) (a.hi i)).2 (a.pos i)
    convert e using 1 <;> ring

/-- Matching moments reduce the endpoint error to a resolvent difference. See `thm:comparison`. -/
theorem comparison {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n) :
    value a 1 - value b 1 ≤
      2 * (value a 1 - shrink (n+2) * value a (shrink (n+2))) := by
  have ha := (sumEnvelope a (n+2) (by omega)).2
  have hb := (sumEnvelope b (n+2) (by omega)).1
  rw [matching a b n h] at ha
  linarith

end ExcessFraction
