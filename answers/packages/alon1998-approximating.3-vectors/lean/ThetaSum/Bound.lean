module

public import ThetaSum.Allocation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaSum



/-- The nonnegative square root grid has covering radius one half. See `lem:grid`. -/
theorem squareGrid (x : ℝ) (hx : 0 ≤ x) :
    ∃ j : ℕ, (x - √(j : ℝ))^2 ≤ 1 / 4 := by
  let j := ⌊(x + 1 / 2)^2⌋₊
  have hu : (j : ℝ) ≤ (x + 1 / 2)^2 := Nat.floor_le (sq_nonneg _)
  have hl : (x + 1 / 2)^2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
  have hs := Real.sqrt_nonneg (j:ℝ)
  have hi : √(j:ℝ) ≤ x + 1/2 := by
    by_contra! hh
    nlinarith
  have lo : x - 1/2 ≤ √(j:ℝ) := by
    by_contra! hh
    nlinarith
  exact ⟨j, by nlinarith⟩

private lemma dual (x l : ℝ) (a : ℕ) (hx : 0 ≤ x) (hl : 0 < l)
    (ha : ∀ b : ℕ, x * √(b:ℝ) - l * b ≤ x * √(a:ℝ) - l * a) :
    x^2 ≤ 4*l * (x * √(a:ℝ) - l * a) + l^2 := by
  obtain ⟨j,hj⟩ := squareGrid (x/(2*l)) (by positivity)
  field_simp at hj
  have hh := mul_le_mul_of_nonneg_left (ha j) (show 0 ≤ l by positivity)
  have hs := congrArg (fun z : ℝ => l^2*z) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j))
  linarith

/-- A finite allocation with the uniform loss per original score. See `thm:allocation`. -/
theorem allocation {n : ℕ} (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∃ i, 0 < p i) (hm : (n : ℝ) ≤ 4 * m) :
    ∃ t : Fin n → ℕ, ∑ i, t i = m ∧
      ((m : ℝ) - n / 4) * ∑ i, (p i)^2 ≤ (value p t)^2 := by
  obtain ⟨t,l,ht,hs⟩ := greedy p m hp hp'
  refine ⟨t,ht,?_⟩
  have bound := sum_le_sum (s := univ) (fun i _ => dual _ _ _ (hp i) hs.1 (hs.2 i))
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← Nat.cast_sum, ht,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  unfold value
  have h := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hm)
  linarith [sq_nonneg ((∑ i, p i * √(t i:ℝ)) - (4*m-n)*l/2)]

end ThetaSum
