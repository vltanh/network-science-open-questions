module

public import HeadSwitch.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HeadSwitch

/-- Sum of projections for an equicorrelated system, `lem:simplex`. -/
theorem simplex {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
    (u : V → X → ℝ) (f : X → ℝ) (β γ : ℝ) (hb : β ≤ 2) (hg : γ ≤ 0)
    (he : ∀ i j, (∑ x, u i x * u j x) = (if i = j then β else 0) + γ) :
    (∑ i, (∑ x, u i x * f x)^2) ≤ 2 * sumSquares f := by
  let c := fun i => ∑ x, u i x * f x
  let v := fun x => ∑ i, c i * u i x
  have hv : (∑ x, v x*f x) = ∑ i, (c i)^2 := by
    simp only [v, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, c, sq]
  have hu (i : V) : (∑ x, u i x*v x) = c i*β + (∑ j, c j)*γ := by
    calc
      _ = ∑ j, ∑ x, c j * (u i x * u j x) := by
        rw [sum_comm (s := univ) (t := univ) (f := fun (j : V) (x : X) =>
          c j * (u i x * u j x))]
        refine sum_congr rfl fun x _ => ?_
        rw [show v x = ∑ j, c j * u j x from rfl, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [← mul_sum, he, mul_add, mul_ite, mul_zero,
          sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← sum_mul]
  have hn : (∑ x, (v x)^2) = β*(∑ i, (c i)^2)+γ*(∑ i, c i)^2 := by
    calc
      _ = ∑ i, c i * (∑ x, u i x*v x) := by
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        simp only [← sum_mul]
        exact sum_congr rfl fun x _ => sq (v x)
      _ = _ := by
        simp_rw [hu]
        simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, sq]
        ring
  have hm : 0 ≤ ∑ x, ((v x)^2 - 4*(v x*f x) + 4*(f x)^2) :=
    sum_nonneg fun x _ => by nlinarith [sq_nonneg (v x - 2*f x)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hv, hn] at hm
  change (∑ i, (c i)^2) ≤ 2 * (∑ x, (f x)^2)
  linarith only [hm, mul_nonpos_of_nonpos_of_nonneg hg (sq_nonneg (∑ i, c i)),
    mul_le_mul_of_nonneg_right hb (sum_nonneg (s := univ) fun i _ => sq_nonneg (c i))]

/-- Linear component of the centered equal-color indicators, `lem:equality`. -/
theorem equalitySum {V : Type} [Fintype V] (b : V → ℝ) (p k m : ℝ)
    (hm : (Fintype.card V : ℝ) = m) (hk : ∑ i, b i = k)
    (hp : m*(m-1)*p = k*(k-1)+(m-k)*(m-k-1)) (i : V) :
    m * ((∑ j, (b i*b j + (1-b i)*(1-b j))) - 1 - (m-1)*p)
      = (2*k-m)*(m*b i-k) := by
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, hk, hm]
  linear_combination -hp

/-- Cost of restoring a frozen-coordinate error, `lem:freeze`. -/
theorem freeze {V : Type} [Fintype V] (x y : V → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    t*(sumSquares x - sumSquares (fun i => x i + y i)) ≤
      sumSquares x + t^2 * sumSquares y := by
  have e (i : V) : t * ((x i)^2 - (x i + y i)^2) ≤ (x i)^2 + t^2 * (y i)^2 := by
    nlinarith [sq_nonneg (x i + t*y i), mul_nonneg ht (sq_nonneg (y i))]
  unfold sumSquares
  simpa only [← mul_sum, sum_add_distrib, sum_sub_distrib] using
    sum_le_sum (s := univ) fun i _ => e i

/-- Combining the projection and switch estimates, `lem:assemble`. -/
theorem assemble (h l c g e a : ℝ) (hh : 0 < h) (hc : 0 ≤ c)
    (hl : c*h ≤ l) (hs : l + g*h ≤ h^2 + e*h) (ha : a ≤ c + g - e) :
    a ≤ h ∧ c*a ≤ l := by
  have e : a ≤ h := by
    apply le_of_mul_le_mul_right _ hh
    nlinarith only [hl, hs, mul_le_mul_of_nonneg_right ha (le_of_lt hh)]
  exact ⟨e,(mul_le_mul_of_nonneg_left e hc).trans hl⟩

end HeadSwitch
