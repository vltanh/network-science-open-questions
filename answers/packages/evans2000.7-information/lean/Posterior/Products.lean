module

public import Posterior.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Posterior

variable {V : Type}

variable {X ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] {p : X → (∀ i, A i) → ℝ}

private theorem marginal_normal (hrow : ∀ x, ∑ y, p x y = 1) (i : ι) (x : X) :
    ∑ z, marginal p i x z = 1 := by
  unfold marginal
  rw [sum_comm]
  simpa using hrow x

theorem marginal_pos [∀ i, Nonempty (A i)] (hp : ∀ x y, 0 < p x y) (i : ι)
    (x : X) (z : A i) : 0 < marginal p i x z := by
  let y : ∀ j, A j := fun j ↦ Classical.choice (inferInstance : Nonempty (A j))
  unfold marginal
  refine sum_pos' (fun t _ ↦ ?_) ⟨Function.update y i z, mem_univ _, ?_⟩
  · split
    · exact (hp x t).le
    · exact le_rfl
  · simpa using hp x (Function.update y i z)

theorem separate_pos [∀ i, Nonempty (A i)] (hp : ∀ x y, 0 < p x y) (x : X) (y : ∀ i, A i) :
    0 < separate p x y := prod_pos fun i _ ↦ marginal_pos hp i x (y i)

private theorem coordinate (m : ∀ i, A i → ℝ) (h : ∀ i, ∑ z, m i z = 1)
    (i : ι) (g : A i → ℝ) :
    ∑ y : (∀ j, A j), (∏ j, m j (y j)) * g (y i) = ∑ z, m i z * g z := by
  let b : ∀ j, A j → ℝ := fun j z ↦ if e : j = i then g (e ▸ z) else 1
  have hb (y : ∀ j, A j) : (∏ j, b j (y j)) = g (y i) := by
    unfold b
    rw [prod_dite_eq']
    simp
  have hm (j : ι) : (∑ z, m j z * b j z) = if j = i then (∑ z, m i z * g z) else 1 := by
    by_cases hj : j = i
    · subst j; simp [b]
    · simp [b, hj, h]
  simp_rw [← hb, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j z ↦ m j z * b j z)]
  simp_rw [hm]
  simp

private theorem out_normal [Fintype X] {a : X → ℝ} (h : ∑ x, a x = 1)
    {Z : Type} [Fintype Z] {r : X → Z → ℝ} (hr : ∀ x, ∑ z, r x z = 1) :
    ∑ z, output a r z = 1 := by
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, hr, mul_one, h]

private theorem upper [Fintype X] [Nonempty X] {Z : Type} [Fintype Z]
    (a : X → ℝ) (r : X → Z → ℝ) (m : Z → ℝ)
    (ha : ∀ x, 0 < a x) (hr : ∀ x z, 0 < r x z)
    (hu : ∑ z, output a r z = 1) (hm : ∀ z, 0 < m z) (hm' : ∑ z, m z = 1) :
    info a r ≤ average a r (fun x z ↦ Real.log (r x z) - Real.log (m z)) := by
  have h : ∑ z, output a r z * (Real.log (m z) - Real.log (output a r z)) ≤ 0 := by
    calc
      _ ≤ ∑ z, (m z - output a r z) := by
        refine sum_le_sum fun z _ ↦ ?_
        have hpos := output_pos ha hr z
        rw [← Real.log_div (hm z).ne' hpos.ne']
        refine (mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hm z) hpos)) hpos.le).trans_eq ?_
        field_simp
      _ = 0 := by rw [sum_sub_distrib, hu, hm', sub_self]
  simp only [info, average, score, mul_sub, sum_sub_distrib]
  refine sub_le_sub_left ?_ _
  simp only [output, sum_mul, mul_sub, sum_sub_distrib] at h
  rw [sum_comm, sum_comm (γ := Z)] at h
  simp only [← mul_sum, mul_assoc] at h
  exact sub_nonpos.mp h

/-- Bound the information of the product channel by its marginal informations. See `lem:product`. -/
theorem productBound {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (a : X → ℝ) (p : X → (∀ i, A i) → ℝ) (ha : ∀ x, 0 < a x) (h : ∑ x, a x = 1)
    (hp : ∀ x y, 0 < p x y) (hrow : ∀ x, ∑ y, p x y = 1) :
    info a (separate p) ≤ ∑ i, info a (marginal p i) := by
  let m (i : ι) := output a (marginal p i)
  have hm (i : ι) : ∑ z, m i z = 1 := out_normal h (marginal_normal hrow i)
  have hp' (i : ι) := marginal_pos hp i
  have hm' (i : ι) := output_pos ha (hp' i)
  let M (y : ∀ i, A i) := ∏ i, m i (y i)
  have hM : ∑ y, M y = 1 := by
    unfold M
    rw [← Fintype.prod_sum m]
    simp [hm]
  have hs (x : X) : ∑ y, separate p x y = 1 := by
    unfold separate
    rw [← Fintype.prod_sum (fun i ↦ marginal p i x)]
    simp [marginal_normal hrow]
  refine (upper a (separate p) M ha (separate_pos hp) (out_normal h hs)
    (fun y ↦ prod_pos fun i _ ↦ hm' i (y i)) hM).trans_eq ?_
  have hlog (x : X) (y : ∀ i, A i) :
      Real.log (separate p x y) - Real.log (M y) = ∑ i, score a (marginal p i) x (y i) := by
    unfold separate M
    rw [Real.log_prod (fun i _ ↦ (hp' i x (y i)).ne'),
      Real.log_prod (fun i _ ↦ (hm' i (y i)).ne'), ← sum_sub_distrib]
    rfl
  unfold info average
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum]
  apply congrArg (a x * ·)
  simp_rw [hlog, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ coordinate (fun j ↦ marginal p j x)
    (fun j ↦ marginal_normal hrow j x) i (score a (marginal p i) x)

/-- Subadditivity for rows dominating their products and submodular log posteriors. See `thm:subadditive`. -/
theorem subadditive {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, LinearOrder (A i)]
    (a : X → ℝ) (p : X → (∀ i, A i) → ℝ) (ha : ∀ x, 0 < a x) (h : ∑ x, a x = 1)
    (hp : ∀ x y, 0 < p x y) (hrow : ∀ x, ∑ y, p x y = 1)
    (hd : dominates p (separate p)) (hs : ∀ x, submodular (score a p x)) :
    info a p ≤ ∑ i, info a (marginal p i) := by
  exact (comparison a p (separate p) ha hp (separate_pos hp) hd hs).trans
    (productBound a p ha h hp hrow)

end Posterior
