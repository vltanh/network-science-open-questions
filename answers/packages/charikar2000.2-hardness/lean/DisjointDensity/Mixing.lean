module

public import DisjointDensity.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type} [Fintype V]

theorem length₂_nonneg (f : V → ℝ) : 0 ≤ length₂ f := Real.sqrt_nonneg _

theorem length₂_sq (f : V → ℝ) : length₂ f ^ 2 = ∑ i, f i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem length₂_mark (S : Finset V) : length₂ (mark S) = Real.sqrt #S := by
  have h : ∀ i, mark S i ^ 2 = mark S i := fun i => by by_cases hi : i ∈ S <;> simp [mark, hi]
  simp only [length₂, h, sum_mark]

/-- A bilinear error bound perturbs every rectangular score by at most the same amount.
See `lem:robust`. -/
theorem robust (V : Type) [Fintype V] (A B : Kernel V) (δ : ℝ)
    (h : Near A B δ) (S T : Finset V) :
    |rectangle A S T - rectangle B S T| ≤ δ * scale S T := by
  have hm := h (mark S) (mark T)
  rw [form_mark, form_mark, length₂_mark, length₂_mark, mul_assoc,
    ← Real.sqrt_mul (Nat.cast_nonneg _)] at hm
  exact hm

theorem action_contraction {H : Kernel V} (hH : Stochastic H) (f : V → ℝ) :
    length₂ (action H f) ≤ length₂ f := by
  have hj (i : V) : action H f i ^ 2 ≤ ∑ j, H i j * f j ^ 2 := by
    let c := action H f i
    have h0 : 0 ≤ ∑ j, H i j * f j ^ 2 - 2 * c * (∑ j, H i j * f j) +
        (∑ j, H i j) * c ^ 2 := by
      simp only [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_nonneg
      intro j _
      linarith only [mul_nonneg (hH.1 i j) (sq_nonneg (f j - c))]
    rw [hH.2.2] at h0
    change 0 ≤ _ - 2 * c * c + 1 * c ^ 2 at h0
    change c ^ 2 ≤ _
    linarith
  apply le_of_sq_le_sq _ (length₂_nonneg f)
  rw [length₂_sq, length₂_sq]
  refine (sum_le_sum (s := univ) (fun i _ => hj i)).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hs : ∑ i, H i j = 1 := by
    rw [sum_congr rfl (fun (i : V) (_ : i ∈ univ) => hH.2.1 i j), hH.2.2]
  rw [← sum_mul, hs, one_mul]

theorem form_compose (A B : Kernel V) (f g : V → ℝ) :
    form (compose A B) f g = form A f (action B g) := by
  unfold form compose action
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem left_compose {A : Kernel V} (hA : Stochastic A) (B : Kernel V) (f g : V → ℝ) :
    form (compose A B) f g = form B (action A f) g := by
  have h (X : Kernel V) (x y : V → ℝ) :
      form X x y = ∑ i, x i * action X y i := by
    simp only [form, action, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [form_compose, form_flip hA.2.1, h, h B]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem action_compose (A B : Kernel V) (f : V → ℝ) :
    action (compose A B) f = action A (action B f) := by
  ext i
  simp only [action, compose, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem form_sum (H E R : Kernel V) (μ : ℝ) (f g : V → ℝ) :
    form (fun i j => H i j + E i j + μ * R i j) f g =
      form H f g + form E f g + μ * form R f g := by
  simp only [form, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem zigzag_near {A P B : Kernel V} {δ : ℝ} (hA : Stochastic A)
    (hP : Stochastic P) (hB : Stochastic B) (hδ : 0 ≤ δ) (h : Near A P δ) :
    Near (threeStep A B) (threeStep P B) (2 * δ) := by
  intro f g
  have h₁ := (h f (action B (action A g))).trans
    (mul_le_mul_of_nonneg_left
      ((action_contraction hB _).trans (action_contraction hA g))
      (mul_nonneg hδ (length₂_nonneg f)))
  have h₂ := (h (action B (action P f)) g).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((action_contraction hB _).trans (action_contraction hP f)) hδ)
      (length₂_nonneg g))
  have hs (K : Kernel V) : form (compose P (compose B K)) f g =
      form K (action B (action P f)) g := by
    rw [left_compose hP, left_compose hB]
  have ht (K : Kernel V) : form (compose K (compose B A)) f g =
      form K f (action B (action A g)) := by
    rw [form_compose, action_compose]
  rw [← ht, ← ht] at h₁
  rw [← hs, ← hs] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  unfold threeStep
  constructor <;> linarith only [h₁, h₂]

/-- Expander replacement changes the bilinear form by at most three mixing errors.
See `lem:replacement`. -/
theorem replacement (V : Type) [Fintype V] (A P B E R : Kernel V) (μ δ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hδ : 0 ≤ δ) (h : Near A P δ) (he : Near E (uniform V) δ) :
    Near (sparse A B E R μ) (calibrated (threeStep P B) R μ) (3 * δ) := by
  intro f g
  have h₁ := zigzag_near hA hP hB hδ h f g
  have h₂ := he f g
  change |form (fun i j => threeStep A B i j + E i j + μ * R i j) f g -
    form (fun i j => threeStep P B i j + uniform V i j + μ * R i j) f g| ≤ _
  rw [form_sum, form_sum]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

end DisjointDensity
