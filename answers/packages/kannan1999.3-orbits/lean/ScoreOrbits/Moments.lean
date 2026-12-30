module

public import ScoreOrbits.Sampling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ScoreOrbits



/-- The ordered second and fourth difference sums reduce to power sums. See `lem:differences`. -/
theorem differences {I : Type} [Fintype I] (a : I → ℝ) (n w g : ℝ)
    (hn : (Fintype.card I : ℝ) = n) (ha : ∑ i, a i = 0)
    (hw : ∑ i, (a i)^2 = w) (hg : ∑ i, (a i)^4 = g) :
    (∑ i, ∑ j, (a i - a j)^2) = 2*n*w ∧
    (∑ i, ∑ j, (a i - a j)^4) = 2*n*g + 6*w^2 := by
  have d : ∀ x y : ℝ, (x-y)^2 = x^2 + y^2 - 2*x*y := by intros; ring
  have e : ∀ x y : ℝ, (x-y)^4 = x^4 + y^4 + 6*x^2*y^2 - 4*x*y^3 - 4*x^3*y := by
    intros; ring
  simp only [d, e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, hn, hw, hg, ha]
  constructor <;> ring

/-- The balanced array exchange has explicit conditional jump moments. See `lem:jumps`. -/
theorem jumps {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (n m N w : ℝ)
    (hn : (Fintype.card I : ℝ) = n) (hN : n*m = N)
    (ha : ∑ i, a i = 0) (hw : ∑ i, (a i)^2 = w) :
    let p := fun i j => (m+a i)*(m-a j)
    let d := fun i j => if i = j then 0 else 8-4*(a i-a j)
    (∑ i, ∑ j, p i j * d i j) = 8*(N^2 - n*m^2 + w) - 8*N*w ∧
    (∑ i, ∑ j, p i j * (d i j)^2) =
      64*(N^2 - n*m^2 + w) - 128*N*w + 32*N*m*w + 32*w^2 := by
  dsimp only
  have one : ∀ i j, (m+a i)*(m-a j)*(if i=j then 0 else 8-4*(a i-a j)) =
      8*m^2 + (8*m-4*m^2)*(a i-a j) - 8*a i*a j -
      4*m*((a i)^2 + (a j)^2 - 2*a i*a j) +
      4*((a i)^2*a j-a i*(a j)^2) -
      (if i=j then 8*(m^2-(a i)^2) else 0) := by
    intro i j
    by_cases e : i=j
    · rw [ite_eq_left e, ite_eq_left e, e]; ring
    rw [ite_eq_right e, ite_eq_right e]; ring
  have two : ∀ i j, (m+a i)*(m-a j)*(if i=j then 0 else 8-4*(a i-a j))^2 =
      64*m^2 + (64*m-64*m^2)*(a i-a j) - 64*a i*a j +
      (16*m^2-64*m)*((a i)^2 + (a j)^2 - 2*a i*a j) +
      64*((a i)^2*a j-a i*(a j)^2) +
      16*m*((a i)^3-(a j)^3-3*(a i)^2*a j+3*a i*(a j)^2) -
      16*((a i)^3*a j+a i*(a j)^3 - 2*(a i)^2*(a j)^2) -
      (if i=j then 64*(m^2-(a i)^2) else 0) := by
    intro i j
    by_cases e : i=j
    · rw [ite_eq_left e, ite_eq_left e, e]; ring
    rw [ite_eq_right e, ite_eq_right e]; ring
  rw [← hN]
  simp only [one, two, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, hn, hw, ha, sum_ite_eq, mem_univ, ite_true]
  constructor <;> ring

/-- A symmetric exchange with linear regression satisfies an exact test identity. See `lem:regression`. -/
theorem regression {I : Type} [Fintype I] (p : I → I → ℝ) (q z f : I → ℝ) (l : ℝ)
    (hs : ∀ i j, p i j = p j i)
    (hd : ∀ i, ∑ j, p i j * (z j - z i) = -l * q i * z i) :
    (∑ i, ∑ j, p i j * (z j-z i) * (f j-f i)) =
      2*l * ∑ i, q i * z i * f i := by
  have a : (∑ i, ∑ j, p i j * (z j-z i) * f i) = -l * ∑ i, q i * z i * f i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, hd]
    ring
  have b : (∑ i, ∑ j, p i j * (z j-z i) * f j) =
      -(∑ i, ∑ j, p i j * (z j-z i) * f i) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs]
    ring
  simp only [mul_sub, sum_sub_distrib] at a b ⊢
  linarith

end ScoreOrbits
