module

public import RootTest.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RootTest

variable {V : Type}

/-- Summing squared deviations counts pairs with common root data. See `lem:gluing`. -/
theorem gluing (I J : Type) [Fintype I] [Fintype J] (w : I → J → ℝ) (q : ℝ) :
    (∑ i, ((∑ j, w i j) - q)^2) =
    (∑ i, ∑ j, ∑ k, w i j * w i k) - 2*q*(∑ i, ∑ j, w i j) + Fintype.card I * q^2 := by
  simp only [← mul_sum, ← sum_mul]
  calc
    _ = ∑ i, ((∑ j, ∑ k, w i j * w i k) - 2*q*(∑ j, w i j) + q^2) := by
      apply sum_congr rfl
      intro i _
      simp only [← mul_sum, ← sum_mul]
      ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul, ← sum_mul]

private theorem startsWith {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (Ds : List (H →ₗ[ℝ] H)) (x : H) : ∃ y, transfer T Ds x = T y := by
  cases Ds with
  | nil => exact ⟨x, rfl⟩
  | cons D Ds => exact ⟨D (transfer T Ds x), rfl⟩

/-- Positive intermediate operators preserve the null space of a symmetric transfer. See `lem:transfer`. -/
theorem transferZero (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) (Ds : List (H →ₗ[ℝ] H)) (hT : SymmetricMap T)
    (hD : ∀ D ∈ Ds, PositiveMap D) (x : H) :
    transfer T Ds x = 0 ↔ T x = 0 := by
  induction Ds with
  | nil => exact Iff.rfl
  | cons D Ds ih =>
    have hd := hD D List.mem_cons_self
    have ht := ih (fun B h => hD B (List.mem_cons_of_mem D h))
    rw [← ht, transfer, LinearMap.comp_apply, LinearMap.comp_apply]
    constructor
    · intro h
      by_contra hne
      have hp := hd _ hne
      obtain ⟨y,hy⟩ := startsWith T Ds x
      have hh : inner ℝ (transfer T Ds x) (D (transfer T Ds x)) = 0 := by
        calc
          _ = inner ℝ (T y) (D (transfer T Ds x)) := by rw [← hy]
          _ = _ := by rw [hT, h, inner_zero_right]
      exact hp.ne' hh
    · intro h
      rw [h, map_zero, map_zero]

end RootTest
