module

public import StarCorners.Defs

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace StarCorners

/-- Averaging over the same star twice has the effect of one average. See `lem:star`. -/
theorem averageAgain {ι : Type} (s : Finset ι) (x : ι → ℂ) :
    average s (average s x) = average s x := by
  funext i
  by_cases h : i ∈ s
  · have he : (s.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨i, h⟩)
    simp only [average, ite_eq_left h]
    rw [sum_congr rfl (g := fun _ => (∑ j ∈ s, x j) / (s.card : ℂ))
      (fun j hj => ite_eq_left hj), sum_const, nsmul_eq_mul]
    field_simp
  · simp [average, h]

/-- Successive star averages give normalized incidence products in vertex coordinates. See `lem:incidence`. -/
theorem incidence {V W I : Type} [Fintype I] (v : I → V) (w : I → W)
    (a : Finset V) (b : Finset W) (d e : ℕ) (x : V → ℂ) (i : I) :
    liftSide v a d (liftSide w b e (pull v x)) i =
      classSum v w a (classSum w v b x) (v i) / ((d : ℂ) * e) := by
  by_cases h : v i ∈ a
  · simp only [liftSide, pull, classSum, ite_eq_left h]
    rw [mul_comm (d : ℂ), ← div_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases h₁ : v j = v i <;> by_cases h₂ : w j ∈ b <;> simp [h₁,h₂, Finset.sum_mul]
  · simp [liftSide, classSum, h]

end StarCorners
