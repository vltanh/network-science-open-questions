module

public import PrimedExcess.Defs

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace PrimedExcess


/-- The normalized residual is a nonzero multiple of the primed recurrence. See `lem:scaling`. -/
theorem scaling (r d m j a b c e f : ℚ) (hm : m = 6*r - 2*d + 3)
    (hj : j = 2*r-d) (hu : m ≠ 4) (hv : m ≠ 6) :
    step m j a b c e f = 108/(m-6) *
      ((r-d/3)*(r-1/2-d/3)*a -
       (r-d/2)*(r-1/2-d/2)*c -
       4/3*(r+1/6-d/3)*(r-1/2-d/3)*b +
       4*(r-d/2)*(r-1/2-d/3)*(r-d/3)/(r-1/6-d/3)*e -
       4*(r+1/6-d/3)*(r-1/2-d/3)*f) := by
  rw [show r-1/2-d/3 = (m-6)/6 by linarith,
      show r-1/2-d/2 = (j-1)/2 by linarith,
      show r+1/6-d/3 = (m-2)/6 by linarith,
      show r-1/6-d/3 = (m-4)/6 by linarith,
      show r-d/3 = (m-3)/6 by linarith, show r-d/2 = j/2 by linarith]
  unfold step
  field_simp [sub_ne_zero.mpr hu, sub_ne_zero.mpr hv]
  ring

/-- The legal entries are determined by increasing j plus twice d. See `lem:unique`. -/
theorem unique (F G : ℕ → S) (hf : law F) (hg : law G)
    (j d : ℕ) (he : Even (j+d)) : coeff d (F j) = coeff d (G j) := by
  generalize hw : j + 2*d = w
  induction w using Nat.strong_induction_on generalizing j d with
  | ind w ih =>
    by_cases hz : j+d = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
      exact hf.1.trans hg.1.symm
    have hc : 3*(orderParam j d - 3) ≠ 0 := by
      have hp : (0:ℚ) < (j:ℚ)+d := by exact_mod_cast (show 0 < j+d by omega)
      unfold orderParam
      have : (0:ℚ) ≤ j := by positivity
      linarith
    have ef := hf.2 j d he
    have eg := hg.2 j d he
    rw [Nat.even_iff] at he
    have hs : ∀ i s : ℕ,
        (s ≤ d → i + 2*(d-s) < w ∧ (i+(d-s))%2 = 0) →
        atShift (F i) d s = atShift (G i) d s := by
      intro i s h
      simp only [atShift, coeff_X_pow_mul']
      split
      next hh => exact ih _ (h hh).1 i _ (Nat.even_iff.mpr (h hh).2) rfl
      rfl
    have h₁ := hs (j+1) 1 (by omega)
    have h₂ := hs j 2 (by omega)
    have h₃ :
        27*(j:ℚ)*(j-1)/(orderParam j d-6)*coeff d (F (j-2)) =
        27*(j:ℚ)*(j-1)/(orderParam j d-6)*coeff d (G (j-2)) := by
      by_cases h : 2 ≤ j
      · rw [ih (j-2+2*d) (by omega) (j-2) d (Nat.even_iff.mpr (by omega)) rfl]
      · have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
    have h₄ :
        36*(j:ℚ)*(orderParam j d-3)/(orderParam j d-4)*atShift (F (j-1)) d 1 =
        36*(j:ℚ)*(orderParam j d-3)/(orderParam j d-4)*atShift (G (j-1)) d 1 := by
      by_cases h : 1 ≤ j
      · rw [hs (j-1) 1 (by omega)]
      · obtain rfl : j = 0 := by omega
        norm_num
    unfold step at ef eg
    rw [h₁, h₂, h₃, h₄] at ef
    exact mul_left_cancel₀ hc (by linear_combination ef - eg)

end PrimedExcess
