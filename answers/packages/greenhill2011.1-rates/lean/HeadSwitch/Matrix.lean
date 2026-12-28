module

public import HeadSwitch.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HeadSwitch

private theorem regularSums {V : Type} [Fintype V] (A : V → V → ℝ) (s : ℝ)
    (hr : ∀ i, ∑ l, A i l = s) (hc : ∀ j, ∑ k, A k j = s) (i j : V) :
    (∑ k, ∑ l, A i l * A k j) = s*s ∧ (∑ k, ∑ l, A i l * A k l) = s*s ∧
    (∑ k, ∑ l, A k l * A k j) = s*s := by
  refine ⟨?_,?_,?_⟩
  · simp only [← sum_mul, ← mul_sum, hr, hc]
  · rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, hr, hc]
  · simp only [← sum_mul, ← mul_sum, hr, hc]

/-- Aggregate switching drift for equal row and column sums, `lem:drift`. -/
theorem drift {V : Type} [Fintype V] (A : V → V → ℝ) (s : ℝ)
    (hr : ∀ i, ∑ l, A i l = s) (hc : ∀ j, ∑ k, A k j = s) (i j : V) :
    flow A i j = ((Fintype.card V : ℝ)*s-s^2)*A i j - s^2 + cube A i j := by
  obtain ⟨u,v,w⟩ := regularSums A s hr hc i j
  have e (k l) : A i j * A k l * (1-A i l) * (1-A k j) -
      (1-A i j) * (1-A k l) * A i l * A k j =
      A i j * (A k l - A i l*A k l - A k l*A k j + A i l*A k j) -
        A i l*A k j + A i l*A k j*A k l := by ring
  unfold flow cube
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, u, v, w,
    sum_const, nsmul_eq_mul, card_univ]
  ring

/-- Singular-value drift in the centered coordinates, `lem:center`. -/
theorem center {V : Type} [Fintype V] (A : V → V → ℝ) (s b : ℝ)
    (hr : ∀ i, ∑ l, A i l = s) (hc : ∀ j, ∑ k, A k j = s)
    (hm : (Fintype.card V : ℝ)*b = s) (i j : V) :
    flow A i j = ((Fintype.card V : ℝ)*s-s^2)*(A i j-b) +
      cube (fun k l => A k l - b) i j := by
  obtain ⟨u,v,w⟩ := regularSums A s hr hc i j
  have e (k l) : (A i l-b)*(A k j-b)*(A k l-b) =
      A i l*A k j*A k l - b*(A i l*A k j + A i l*A k l + A k l*A k j)
        + b^2*(A i l+A k j+A k l) - b^3 := by ring
  rw [drift A s hr hc]
  unfold cube
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, hc, u, v, w,
    sum_const, nsmul_eq_mul, card_univ]
  rw [← hm]
  ring

/-- Fourth-moment identity for a symmetric rank update, `lem:quartic`. -/
theorem quartic {V : Type} [Fintype V] (M : V → V → ℝ)
    (u w : V → ℝ) (v : ℝ) (h : ∀ i j, M i j = M j i) :
    normSq (fun i j => M i j + u i*w j + w i*u j + v*u i*u j)
      = normSq M + 4*form M u w + 2*v*form M u u
        + 2*sumSquares u*sumSquares w + 2*(∑ i, u i*w i)^2
        + 4*v*sumSquares u*(∑ i, u i*w i) + v^2*(sumSquares u)^2 := by
  have e (i j) : (M i j + u i*w j + w i*u j + v*u i*u j)^2 =
      (M i j)^2 + 2*(M i j*u i*w j) + 2*(M j i*u j*w i) + 2*v*(M i j*u i*u j)
      + (u i)^2*(w j)^2 + (w i)^2*(u j)^2 + 2*((u i*w i)*(u j*w j))
      + 2*v*((u i)^2*(u j*w j)) + 2*v*((u i*w i)*(u j)^2)
      + v^2*((u i)^2*(u j)^2) := by rw [h j i]; ring
  have symm : (∑ i, ∑ j, M j i*u j*w i) = form M u w := sum_comm
  conv_lhs =>
    unfold normSq
    simp only [e, sum_add_distrib, ← mul_sum, symm]
  unfold normSq form sumSquares
  simp only [← sum_mul]
  ring

end HeadSwitch
