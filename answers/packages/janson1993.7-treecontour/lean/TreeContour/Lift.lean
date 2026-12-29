module

public import TreeContour.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeContour



/-- The dilation preserves each exponential coefficient, including degree zero. See `lem:scale`. -/
theorem scale (j l : ℕ) (c : ℝ) (hc : 0 < c) :
    dilate j l c * (2 * (l : ℝ)/c)^(2*l) = (j : ℝ)^(2*l) := by
  rw [dilate, ← mul_pow]
  by_cases h : l = 0
  · simp [h]
  have hl : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  congr 1
  field_simp

lemma pairs_pos (m : ℕ) : 0 < pairs m := by
  unfold pairs
  positivity

/-- The lifted contribution has the graph coefficient. See `lem:coefficient`. -/
theorem coefficient (n m j l : ℕ) (d c : ℝ) (hc : 0 < c) :
    pairs m / Nat.factorial n * weight n m j l d *
      (dilate j l c * (2 * (l : ℝ)/c)^(2*l) / Nat.factorial (2*l)) =
      d * (j : ℝ)^(2*l) / (2^l * Nat.factorial l * Nat.factorial j) := by
  rw [scale j l c hc]
  have hm := pairs_pos m
  have hj : 0 < (Nat.factorial j : ℝ) := by positivity
  have hn : 0 < (Nat.factorial n : ℝ) := by positivity
  have hl : 0 < (Nat.factorial (2*l) : ℝ) := by positivity
  have ht : 0 < (Nat.factorial l : ℝ) := by positivity
  unfold weight
  unfold pairs at *
  field_simp

/-- The angular normalizer is positive. See `lem:positive`. -/
theorem height_pos (j : ℕ) : 0 < height j := by
  by_cases h : j = 0
  · simp [h, height]
  have hj : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold height
  positivity

/-- Successive normalizers decrease strictly. See `lem:decrease`. -/
theorem decrease (j : ℕ) : height (j+1) < height j := by
  by_cases h : j = 0
  · simp [h, height]
  have hj : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hr : ((j + 1 : ℝ)/j)^j < Real.exp 1 := by
    calc
      _ < (Real.exp (1/(j:ℝ)))^j := by
        apply pow_lt_pow_left₀ _ (by positivity) h
        rw [add_div, div_self hj.ne', add_comm]
        exact Real.add_one_lt_exp (by positivity)
      _ = _ := by rw [← Real.exp_natCast_mul, mul_one_div_cancel hj.ne']
  have h' : (j + 1 : ℝ)^j < Real.exp 1 * (j:ℝ)^j := by
    rw [div_pow, div_lt_iff₀ (by positivity)] at hr
    exact hr
  have hf : 0 < (Nat.factorial j : ℝ) := by positivity
  unfold height
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, neg_add, Real.exp_add, Real.exp_neg 1,
    pow_succ]
  field_simp
  linarith

/-- The peak ratio cannot increase a coefficient ratio. See `lem:peak`. -/
theorem peak (m l : ℕ) (h : l ≤ m) : 0 < height (2*m) / height (2*l) ∧
    height (2*m) / height (2*l) ≤ 1 := by
  have hmono : StrictAnti height := strictAnti_nat_of_succ_lt decrease
  exact ⟨div_pos (height_pos _) (height_pos _),
    (div_le_one (height_pos _)).mpr (hmono.antitone (by omega))⟩

end TreeContour
