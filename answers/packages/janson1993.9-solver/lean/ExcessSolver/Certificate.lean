module

public import ExcessSolver.Jets

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver


private def series (f g : S) (t : Term) : S :=
  C t.scalar * D^[t.order] (X^t.shift * f^t.column * g)

private lemma lift (A G : P) (f : S) (he : sub f A = 0) (t : Term)
    (h : ℕ) (ho : t.order ≤ h) :
    sub f (numerator A G h t) = sub f (H A)^(2*h) * series f (sub f G) t := by
  have hz : sub f z = X := by simp [sub, z, MvPolynomial.eval₂Hom_X']
  have hv : sub f v = f := by simp [sub, v, MvPolynomial.eval₂Hom_X']
  have hc : sub f (MvPolynomial.C t.scalar) = C t.scalar := by simp [sub]
  simp only [numerator, map_mul, map_pow, hz, hv, hc, series]
  rw [show 2*h = 2*(h-t.order) + 2*t.order by omega, pow_add]
  linear_combination -C t.scalar * sub f (H A)^(2*(h-t.order)) *
    jets A G f he t.column t.shift t.order

private lemma extract (f g : S) (d : ℕ) (t : Term) :
    coeff d (series f g t) = entry f g d t := by
  have h (k : ℕ) (a : S) : coeff d (D^[k] a) = (d:ℚ)^k * coeff d a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', coeff_D, ih, pow_succ]
      ring
  rw [series, coeff_C_mul, h, entry, mul_assoc t.scalar]

/-- Polynomial divisibility certifies every row of the coefficient recurrence. See `thm:certificate`. -/
theorem certificate {ι : Type} (I : Finset ι) (t : ι → Term)
    (A G : P) (f : S) (l h d : ℕ)
    (hf : coeff 0 f = 1) (he : sub f A = 0) (hw : origin (part 2 A) ≠ 0)
    (ho : ∀ i ∈ I, (t i).order ≤ h)
    (hc : A ∣ v^l * ∑ i ∈ I, numerator A G h (t i)) :
    ∑ i ∈ I, entry f (sub f G) d (t i) = 0 := by
  obtain ⟨p,hp⟩ := hc
  have hs := congrArg (sub f) hp
  rw [map_mul, map_mul, he, zero_mul, map_sum] at hs
  have hu : sub f v ≠ 0 := by
    simp only [sub, v, MvPolynomial.eval₂Hom_X']
    norm_num
    exact fun h => by simp [h] at hf
  have hy : sub f (H A) ≠ 0 := by
    rw [H, map_mul]
    refine mul_ne_zero hu ?_
    intro h
    apply hw
    rw [← sub_origin f hf, h, map_zero]
  rw [map_pow] at hs
  have h₁ := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hu)
  have h₂ : sub f (H A)^(2*h) * ∑ i ∈ I, series f (sub f G) (t i) = 0 := by
    rw [mul_sum, ← h₁]
    exact sum_congr rfl fun i hi => (lift A G f he (t i) h (ho i hi)).symm
  have h₃ := (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hy)
  simpa only [map_sum, map_zero, extract] using congrArg (coeff d) h₃

end ExcessSolver
