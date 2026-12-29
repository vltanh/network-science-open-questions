module

public import RankTilt.Tilt
public import RankTilt.Swaps

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

/-- Average the auxiliary difference tests at a fixed order. See `eq:test`. -/
theorem centeredTests {I : Type} [Fintype I] (X : I → ℝ) (p : ℝ)
    (h : ∑ i, X i = (Fintype.card I : ℝ) * p) (e f : I) (z : ℝ) :
    (∑ i, ∑ j, (X e-X i)*(X f-X j)*z) =
      (Fintype.card I : ℝ)^2 * (X e-p)*(X f-p)*z := by
  have he (a : I) : (∑ i, (X a - X i)) = (Fintype.card I : ℝ) * (X a-p) := by
    rw [sum_sub_distrib, h, sum_const, card_univ, nsmul_eq_mul, mul_sub]
  calc
    _ = (∑ i, (X e-X i)) * (∑ j, (X f-X j)) * z := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
    _ = _ := by rw [he, he]; ring

private theorem tangent (x y : ℝ) :
    Real.exp x + (y-x)*Real.exp x ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at h
  linarith

/-- Global quadratic remainder with a weight at each endpoint. -/
theorem exponentialError (x y : ℝ) :
    |Real.exp y - Real.exp x - (y-x)*Real.exp x| ≤
      (y-x)^2 * (Real.exp y + Real.exp x) := by
  have hx := tangent x y
  have hy := tangent y x
  rw [abs_of_nonneg (by linarith)]
  have h₀ : Real.exp y - Real.exp x - (y-x)*Real.exp x ≤
      (y-x)*(Real.exp y - Real.exp x) := by linarith
  refine h₀.trans ?_
  rcases le_total x y with h|h
  · have h₁ := mul_le_mul_of_nonneg_left (increment y x h) (sub_nonneg.mpr h)
    linarith [mul_nonneg (sq_nonneg (y-x)) (Real.exp_pos x).le]
  have h₁ := mul_le_mul_of_nonneg_left (increment x y h) (sub_nonneg.mpr h)
  linarith [mul_nonneg (sq_nonneg (y-x)) (Real.exp_pos y).le]

private theorem weight_error {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (b : ℝ)
    (x y : Ω) (r : ℝ) (h : |F y - F x| ≤ r) :
    |tilted F b y - tilted F b x - b*tilted F b x * (F y-F x)| ≤
      b^2 * r^2 * (tilted F b y + tilted F b x) := by
  have hp := partition_pos F b
  have h₁ := exponentialError (b * F x) (b * F y)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₂
  have h₃ : (b * F y - b * F x)^2 ≤ b^2 * r^2 := by
    rw [← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  unfold tilted
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul]
  rw [abs_of_pos hp]
  calc
    _ = |Real.exp (b*F y) - Real.exp (b*F x) -
            (b*F y-b*F x)*Real.exp (b*F x)| := by
      congr 1
      field_simp
    _ ≤ _ := by
      refine h₁.trans ?_
      rw [← add_div, mul_assoc, div_mul_cancel₀ _ hp.ne']
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)

private theorem local_mixed {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (σ τ : Equiv.Perm Ω) (F : Ω → ℝ) (b : ℝ) (x : Ω) (r : ℝ)
    (hs : |F (σ x) - F x| ≤ r) (ht : |F (τ x) - F x| ≤ r)
    (hc : |F (σ (τ x)) - F x| ≤ r) :
    let w := tilted F b
    |mixed σ τ w x - b*w x*mixed σ τ F x| ≤
      b^2*r^2 * (3*w x + w (σ x) + w (τ x) + w (σ (τ x))) := by
  have h₁ := abs_le.mp (weight_error F b x _ r hs)
  have h₂ := abs_le.mp (weight_error F b x _ r ht)
  have h₃ := abs_le.mp (weight_error F b x _ r hc)
  dsimp [mixed]
  exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.2,h₃.1],
    by linarith only [h₁.1,h₂.1,h₃.2]⟩

private theorem four_weights {Ω : Type} [Fintype Ω]
    (σ τ : Equiv.Perm Ω) (w f : Ω → ℝ)
    (hs : ∀ x, f (σ x) = f x) (ht : ∀ x, f (τ x) = f x) :
    (∑ x, f x * (3*w x + w (σ x) + w (τ x) + w (σ (τ x)))) =
        6 * ∑ x, w x * f x := by
  have hs' := Equiv.sum_comp σ (fun x => f x * w x)
  have ht' := Equiv.sum_comp τ (fun x => f x * w x)
  have hu' := Equiv.sum_comp (τ.trans σ) (fun x => f x * w x)
  simp only [hs,ht,Equiv.trans_apply] at hs' ht' hu'
  have h (x) : f x * (3 * w x) = 3 * (f x * w x) := by ring
  simp only [mul_add, h, sum_add_distrib, ← mul_sum, hs', ht', hu']
  rw [show (∑ x, w x * f x) = ∑ x, f x * w x from
    sum_congr rfl (fun _ _ => mul_comm _ _)]
  ring

/-- Signed first-order drift with a quadratic remainder under the tilted law. See `eq:swap`. -/
theorem mixedEstimate {Ω : Type} [Fintype Ω] [Nonempty Ω] (σ τ : Equiv.Perm Ω)
    (F B R : Ω → ℝ) (b : ℝ)
    (hs : ∀ x, B (σ x) = -B x) (ht : ∀ x, B (τ x) = -B x)
    (hr : ∀ x, R (σ x) = R x ∧ R (τ x) = R x)
    (h : ∀ x, |F (σ x) - F x| ≤ R x ∧ |F (τ x) - F x| ≤ R x ∧
      |F (σ (τ x)) - F x| ≤ R x) :
    |4 * mean F b B - b * mean F b (fun x => B x * mixed σ τ F x)| ≤
      6*b^2 * mean F b (fun x => |B x| * R x ^ 2) := by
  let w := tilted F b
  let f (x : Ω) := |B x| * R x ^ 2
  have hf := four_weights σ τ w f
    (fun x => by simp [f, hs x, (hr x).1]) (fun x => by simp [f, ht x, (hr x).2])
  have h₁ : 4 * mean F b B = ∑ x, B x * mixed σ τ w x := by
    rw [difference σ τ w B hs ht]
    exact congrArg (4 * ·) (sum_congr rfl (fun _ _ => mul_comm _ _))
  have h₂ : b * mean F b (fun x => B x * mixed σ τ F x) =
      ∑ x, B x * (b * w x * mixed σ τ F x) := by
    unfold mean
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold w; ring
  rw [h₁,h₂,← sum_sub_distrib]
  calc
    _ ≤ ∑ x, |B x * mixed σ τ w x - B x * (b*w x*mixed σ τ F x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, b^2 * (f x * (3*w x + w (σ x) + w (τ x) + w (σ (τ x)))) := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub, abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left
        (local_mixed σ τ F b x (R x) (h x).1 (h x).2.1 (h x).2.2) (abs_nonneg _)) ?_
      unfold f w
      exact le_of_eq (by ring)
    _ = _ := by
      rw [← mul_sum, hf]
      unfold mean f w
      ring

end RankTilt
