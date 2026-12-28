module

public import SubsetPaths.Loads
public import SubsetPaths.Rounding
public import SubsetPaths.Mixing

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SubsetPaths

/-- Seed translations preserve the data in `lem:extract`. -/
theorem extract {Ω B C : Type} [Fintype Ω] [AddGroup B] [Fintype B]
    (data : Ω → C) (seed : Ω → B) (f : C → B → ℝ)
    (ht : ∀ b, ∃ τ : Equiv.Perm Ω, ∀ w, data (τ w) = data w ∧ seed (τ w) = seed w + b) :
    (Fintype.card B : ℝ) * (∑ w, f (data w) (seed w)) = ∑ w, ∑ b, f (data w) b := by
  have line (b : B) :
      ∑ w, f (data w) (seed w + b) = ∑ w, f (data w) (seed w) := by
    obtain ⟨τ, hτ⟩ := ht b
    exact Fintype.sum_equiv τ _ _ fun w => by rw [(hτ w).1, (hτ w).2]
  calc
    _ = ∑ _ : B, ∑ w, f (data w) (seed w) := by simp
    _ = ∑ b, ∑ w, f (data w) (seed w + b) := sum_congr rfl (fun b _ => (line b).symm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      exact Fintype.sum_equiv (Equiv.addLeft (seed w)) _ _ fun b => rfl

/-- Aggregate central and exceptional loads as in `lem:aggregate`. -/
theorem aggregate {I : Type} [Fintype I] (u v : I → ℝ) (s : Finset I)
    {ε δ B : ℝ} (hu : ∀ i, 0 ≤ u i) (he : 0 ≤ ε) (hb : 0 ≤ B)
    (hs : ∑ i ∈ sᶜ, u i ≤ δ * ∑ i, u i)
    (hc : ∀ i ∈ s, |v i - u i| ≤ ε * u i)
    (ht : ∀ i ∈ sᶜ, |v i - u i| ≤ B * u i) :
    |∑ i, v i - ∑ i, u i| ≤ (ε + B * δ) * ∑ i, u i := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_add_sum_compl s]
  calc
    _ ≤ (∑ i ∈ s, ε * u i) + ∑ i ∈ sᶜ, B * u i :=
      add_le_add (sum_le_sum hc) (sum_le_sum ht)
    _ ≤ ε * (∑ i, u i) + B * (δ * ∑ i, u i) := by
      rw [← mul_sum, ← mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu i)) he)
        (mul_le_mul_of_nonneg_left hs hb)
    _ = _ := by ring

/-- Affine drift of the distance chain in `lem:drift`. -/
theorem drift (k b j : ℝ) (hk : k ≠ 0) (hb : b ≠ 0) (hn : k+b ≠ 0) :
    ((k-j)*(b-j)-j^2) / (k*b) = (k+b) / (k*b) * (k*b / (k+b) - j) := by
  field_simp
  ring

private theorem crossFlux {X : Type} [Fintype X] (s : Finset X) (f : X → ℝ)
    (w : X → X → ℝ) (hs : ∀ i j, w i j = w j i) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, w i j * (f j - f i)) =
      ∑ i ∈ s, ∑ j, w i j * (f j - f i) := by
  have inner : ∑ i ∈ s, ∑ j ∈ s, w i j * (f j - f i) = 0 := by
    apply eq_zero_of_neg_eq
    rw [← sum_neg_distrib, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hs i j]
    ring
  conv_rhs =>
    arg 2
    ext i
    rw [← sum_add_sum_compl s]
  rw [sum_add_distrib, inner, zero_add]

/-- A reversible cut with unit increments attains the drift identity in `thm:radial`. -/
theorem radial {X : Type} [Fintype X] (s : Finset X) (π f : X → ℝ) (P : X → X → ℝ)
    (g μ : ℝ) (hn : ∑ i, π i = 1) (hm : ∑ i, π i * f i = μ)
    (hr : ∀ i j, π i * P i j = π j * P j i)
    (hd : ∀ i, ∑ j, P i j * (f j - f i) = g * (μ - f i))
    (hs : ∀ i ∈ s, ∀ j ∈ sᶜ, P i j ≠ 0 → f j - f i = 1) :
    ∑ i ∈ s, ∑ j ∈ sᶜ, π i * P i j =
      g * ∑ i ∈ s, ∑ j ∈ sᶜ, π i * π j * (f j - f i) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ sᶜ, π i * P i j * (f j - f i) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      by_cases h : P i j = 0
      · simp [h]
      rw [hs i hi j hj h, mul_one]
    _ = ∑ i ∈ s, ∑ j, π i * P i j * (f j - f i) :=
      crossFlux s f (fun i j => π i * P i j) hr
    _ = g * ∑ i ∈ s, ∑ j, π i * π j * (f j - f i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_assoc, ← mul_sum]
      rw [hd i]
      have hmean : ∑ j, π j * (f j - f i) = μ - f i := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, hn, one_mul]
      rw [hmean]
      ring
    _ = _ := by
      rw [crossFlux s f (fun i j => π i * π j) (fun i j => mul_comm _ _)]

end SubsetPaths
