module

public import PacketMix.Transfers

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

private lemma exp_step (x z k : ℝ) (hk : 0 < k) :
    Real.exp (-x/k) * (1 - z/k + down z ^ 2/(4*k^2)) ≤
      Real.exp (-(x+z)/k) := by
  rw [show -(x+z)/k = -x/k + -z/k by ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold down
  rcases le_total z 0 with h | h
  · rw [max_eq_left (by linarith), show -z/k = (-z/k/2) + (-z/k/2) by ring, Real.exp_add]
    have ha : 0 ≤ -z/k/2 := by
      have : 0 ≤ -z := by linarith
      positivity
    have he := Real.add_one_le_exp (-z/k/2)
    have hb : 1 - z/k + (-z)^2 / (4*k^2) = (-z/k/2 + 1)^2 := by ring
    rw [hb, ← sq]
    gcongr
  · rw [max_eq_right (by linarith)]
    rw [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-z/k)

private lemma point (r x z : ℝ) (hr : 0 < r) :
    potential r (x+z) - potential r x ≤
      (1 + Real.exp (-x/2)/2 + Real.exp (-x/r)) * z -
      (Real.exp (-x/2)/16 + Real.exp (-x/r)/(4*r)) * down z ^ 2 := by
  have h₁ := exp_step x z 2 (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (exp_step x z r hr) hr.le
  have he : r * (Real.exp (-x/r) * (1 - z/r + down z ^ 2/(4*r^2))) =
      r * Real.exp (-x/r) - Real.exp (-x/r) * z +
      Real.exp (-x/r)/(4*r) * down z ^ 2 := by field_simp
  rw [he] at h₂
  unfold potential
  linarith

/-- A downward second moment offsets the outward mean drift. See `lem:drift`. -/
theorem drift {V : Type} [Fintype V] (p z : V → ℝ) (r x a : ℝ)
    (hr : 1 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i)
    (hu : 3 * (∑ i, p i * z i) ≤ a * Real.exp (-x/2))
    (hd : 16 * a ≤ ∑ i, p i * down (z i) ^ 2) :
    ∑ i, p i * (potential r (x + z i) - potential r x) ≤
      -(a/r) * Real.exp (-x/r) := by
  have hr' : 0 < r := by linarith
  let B := 1 + Real.exp (-x/2)/2 + Real.exp (-x/r)
  let A := Real.exp (-x/2)/16 + Real.exp (-x/r)/(4*r)
  have hb : 0 ≤ B := by unfold B; positivity
  have hb' : B ≤ 3 := by
    have h₁ : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₂ : Real.exp (-x/r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hr'.le)
    unfold B
    linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hu' : B * (∑ i, p i * z i) ≤ a * Real.exp (-x/2) := by
    nlinarith [mul_le_mul_of_nonneg_left hu hb, mul_le_mul_of_nonneg_right hb'
      (mul_nonneg ha (Real.exp_pos (-x/2)).le)]
  calc
    _ ≤ ∑ i, (B * (p i * z i) - A * (p i * down (z i)^2)) := by
      refine sum_le_sum fun i _ => ?_
      have h : potential r (x+z i) - potential r x ≤ B * z i - A * down (z i)^2 :=
        point r x (z i) hr'
      linarith [mul_le_mul_of_nonneg_left h (hp i)]
    _ ≤ a * Real.exp (-x/2) - A * (16*a) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      exact sub_le_sub hu' (mul_le_mul_of_nonneg_left hd hA)
    _ ≤ _ := by
      unfold A
      field_simp
      nlinarith [mul_nonneg ha (Real.exp_pos (-(x/r))).le]

end PacketMix
