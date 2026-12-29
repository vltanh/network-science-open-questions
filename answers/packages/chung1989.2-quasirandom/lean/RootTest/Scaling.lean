module

public import RootTest.Rows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RootTest

variable {V : Type}

private theorem strictEntropy (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a-b)*(Real.log a - Real.log b) ∧
    ((a-b)*(Real.log a - Real.log b) = 0 → Real.log a - Real.log b = 0) := by
  rcases lt_trichotomy a b with h|h|h
  · have h' := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log ha h))
    exact ⟨h'.le, fun e => (h'.ne' e).elim⟩
  · simp [h]
  · have h' := mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hb h))
    exact ⟨h'.le, fun e => (h'.ne' e).elim⟩

private theorem evenZero [Fintype V] (P : V → V → ℝ) (x h : V → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hu : ∀ i, 0 < act P x i) (hc : evenReach P)
    (hz : ∀ i j, 0 < P i j → h i + h j = 0) (i : V) : h i = 0 := by
  have he (j : V) : h i = h j := by
    induction hc i j with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨z,hb,hc⟩ := hbc
      linarith [hz b z hb, hz c z hc]
  have hj : ∃ j, 0 < P i j := by
    by_contra! hn
    have hv := hu i
    have h0 j := le_antisymm (hn j) (hp i j)
    simp [act, h0] at hv
  obtain ⟨j, hj⟩ := hj
  linarith [hz i j hj, he j]

/-- Symmetric kernels with connected even steps give uniqueness for dominant first powers. See `thm:scaling`. -/
theorem scalingRows (V : Type) [Fintype V] (P : V → V → ℝ) (x y : V → ℝ)
    (r s : ℕ) (hr : s ≤ r) (hs : 0 < s)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hu : ∀ i, 0 < act P x i) (hv : ∀ i, 0 < act P y i)
    (he : equalScores P x y r s)
    (hp : ∀ i j, 0 ≤ P i j) (hsym : ∀ i j, P i j = P j i) (hc : evenReach P) :
    x = y := by
  let h := fun i => Real.log (x i) - Real.log (y i)
  let D := fun i j => P i j * (x i * x j - y i * y j)
  have hr' : 0 < r := lt_of_lt_of_le hs hr
  have hm i : (x i * act P x i - y i * act P y i) * h i ≤ 0 :=
    (monotoneScores r s hr' hs _ _ _ _ (hx i) (hy i) (hu i) (hv i) (he i)).2.2 hr
  have ht (i) : ∑ j, D i j * h i ≤ 0 := by
    rw [← sum_mul]
    have hrow : ∑ j, D i j = x i * act P x i - y i * act P y i := by
      simp only [act, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => by unfold D; ring)
    exact hrow ▸ hm i
  have hd (i j) : D i j = D j i := by unfold D; rw [hsym]; ring
  have hle : ∑ i, ∑ j, D i j * (h i + h j) ≤ 0 := by
    have hu' : ∑ i, ∑ j, D i j * h i ≤ 0 := sum_nonpos fun i _ => ht i
    have hv' : ∑ i, ∑ j, D i j * h j ≤ 0 := by
      rw [sum_comm]
      refine sum_nonpos fun j _ => le_trans ?_ (ht j)
      exact le_of_eq (sum_congr rfl fun i _ => by rw [hd])
    simp only [mul_add, sum_add_distrib]
    exact add_nonpos hu' hv'
  have he' (i j) :
      0 ≤ (x i*x j-y i*y j)*(h i+h j) ∧
      ((x i*x j-y i*y j)*(h i+h j) = 0 → h i+h j = 0) := by
    rw [show h i+h j = Real.log (x i*x j) - Real.log (y i*y j) by
      rw [Real.log_mul (hx i).ne' (hx j).ne', Real.log_mul (hy i).ne' (hy j).ne']
      unfold h
      ring]
    exact strictEntropy _ _ (mul_pos (hx i) (hx j)) (mul_pos (hy i) (hy j))
  have hn i j (_ : j ∈ (univ : Finset V)) : 0 ≤ D i j * (h i+h j) := by
    unfold D
    rw [mul_assoc]
    exact mul_nonneg (hp i j) (he' i j).1
  have hn' := fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg (hn i)
  have hz := (sum_eq_zero_iff_of_nonneg hn').mp (hle.antisymm (sum_nonneg hn'))
  have hw (i j) (hij : 0 < P i j) : h i+h j = 0 := by
    have hg := (sum_eq_zero_iff_of_nonneg (hn i)).mp (hz i (mem_univ _)) j (mem_univ _)
    unfold D at hg
    rw [mul_assoc] at hg
    exact (he' i j).2 ((mul_eq_zero.mp hg).resolve_left hij.ne')
  funext i
  exact Real.log_injOn_pos (hx i) (hy i) (sub_eq_zero.mp (evenZero P x h hp hu hc hw i))

end RootTest
