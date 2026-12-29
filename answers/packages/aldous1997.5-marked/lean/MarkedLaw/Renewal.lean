module

public import MarkedLaw.Insertion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedLaw



/-- The logarithmic derivative reduces the area recurrence to a linear equation. See `lem:riccati`. -/
theorem riccati (z v w : ℝ) :
    (-1+z/2+3*z^2*v)^2 - 1 - z*(-1+z/2+3*z^2*v) +
      3*z^2*(1/2+6*z*v+3*z^2*(w-v^2)) =
    z^2 * (5/4 + (18*z-6)*v + 9*z^2*w) := by
  ring

/-- Consecutive coefficients satisfy a linear recurrence. See `lem:step`. -/
theorem step (n : ℕ) :
    6*((n:ℝ)+1) * coefficient (n+1) =
      (9*(n:ℝ)*((n:ℝ)+1)+5/4) * coefficient n := by
  rw [coefficient]
  unfold ratio
  field_simp
  ring

/-- Uniform cubic damping holds for parameters bounded above. See `lem:damping`. -/
theorem damping (t b s : ℝ) (hb : 0 ≤ b) (ht : t ≤ b) (hs : 0 ≤ s) :
    s^3/8 - 32*b^3/3 ≤ F t s := by
  unfold F
  have h := mul_nonneg (sq_nonneg (s-8*b)) (show 0 ≤ s+4*b by positivity)
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg s), mul_nonneg hs (sq_nonneg t)]

/-- The weighted kernel masses decay geometrically along each parity. See `lem:kernel`. -/
theorem kernel (r : ℝ) (hr : 0 < r) :
    ratio r * ratio (r+1) * (r/2) /
      ((3*r/2)*(3*r/2+1)*(3*r/2+2)) ≤ 1/3 := by
  unfold ratio
  field_simp
  ring_nf
  linarith [sq_nonneg r, pow_nonneg hr.le 3, pow_nonneg hr.le 4]

/-- A uniform contraction on a half-line implies uniqueness. See `lem:contract`. -/
theorem contraction (f : ℝ → ℝ) (b M q : ℝ) (hq : q < 1)
    (hb : ∀ t ≤ b, |f t| ≤ M)
    (hs : ∀ c : ℝ, (∀ t ≤ b, |f t| ≤ c) → ∀ t ≤ b, |f t| ≤ q*c) :
    ∀ t ≤ b, f t = 0 := by
  let S := {x : ℝ | ∃ t ≤ b, x = |f t|}
  have he : S.Nonempty := ⟨|f b|, b, le_rfl, rfl⟩
  have hm : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hb t ht
  have hu (t : ℝ) (ht : t ≤ b) : |f t| ≤ sSup S := le_csSup hm ⟨t, ht, rfl⟩
  have hv : sSup S ≤ q * sSup S := by
    refine csSup_le he ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hs _ hu t ht
  intro t ht
  by_contra h
  have hpos := lt_of_lt_of_le (abs_pos.mpr h) (hu t ht)
  linarith [mul_lt_mul_of_pos_right hq hpos]

end MarkedLaw
