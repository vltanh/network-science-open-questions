module

public import FiniteCheeger.Trial

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteCheeger

private theorem arcDrift {r : ℝ} (hr : 0 < r) : curve r = arc (drift r) := by
  have h : 1 - (drift r)^2 = (2*r/(1+r^2))^2 := by
    unfold drift
    field_simp
    ring
  rw [arc,h,Real.sqrt_sq (by positivity),curve]
  field_simp
  ring

/-- Any prescribed conductance strictly between zero and one, `thm:prescribed`. -/
theorem prescribed {h : ℝ} (hp : 0 < h) (hu : h < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ drift r = h ∧ curve r = arc h ∧
      ∀ N : ℕ, arc h < trial N r ∧ trial N r ≤ arc h + 1 / ((N:ℝ)+1) := by
  let r := Real.sqrt ((1-h)/(1+h))
  have hp' : 0 < (1-h)/(1+h) := div_pos (sub_pos.mpr hu) (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 hp'
  have hr2 : r^2 = (1-h)/(1+h) := Real.sq_sqrt hp'.le
  have hl : r < 1 := by
    have hh : r^2 < 1 := by
      rw [hr2,div_lt_iff₀ (by positivity)]
      linarith
    nlinarith
  have he : drift r = h := by
    rw [drift,div_eq_iff (by positivity),hr2]
    field_simp
    ring
  have hc := (arcDrift hr).trans (congrArg arc he)
  refine ⟨r,hr,hl,he,hc,fun N => ?_⟩
  rw [← hc]
  exact (pathTrial hr hl N).2.2

private theorem upperBranch {h : ℝ} (hp : 4/5 ≤ h) : lower h = (4*h-2)/3 := by
  rcases hp.eq_or_lt with h|h
  · subst h
    have h0 : Real.sqrt (1-(4/5:ℝ)^2) = 3/5 := by
      rw [show 1-(4/5:ℝ)^2 = (3/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [lower,ite_eq_left le_rfl,arc,h0]
    norm_num
  rw [lower,ite_eq_right (not_le_of_gt h)]

/-- Scaling and constant killing realize the linear branch, `thm:shift`. -/
theorem shifted {h : ℝ} (hp : 4/5 ≤ h) (hu : h < 2) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b * drift (1/3) + 2*(1-b) = h ∧
      ∀ N : ℕ, lower h < b * trial N (1/3) + 2*(1-b) ∧
        b * trial N (1/3) + 2*(1-b) ≤ lower h + 1 / ((N:ℝ)+1) := by
  let b := 5*(2-h)/6
  have hb : 0 < b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  have he : b * drift (1/3) + 2*(1-b) = h := by unfold b drift; ring
  have hu' : b * curve (1/3) + 2*(1-b) = lower h := by
    rw [upperBranch hp]
    unfold b curve
    ring
  refine ⟨b,hb,hb',he,fun N => ?_⟩
  obtain ⟨h1,h2⟩ := (pathTrial (r:=1/3) (by norm_num) (by norm_num) N).2.2
  rw [← hu']
  refine ⟨add_lt_add_left (mul_lt_mul_of_pos_left h1 hb) _,?_⟩
  have h3 := mul_le_mul_of_nonneg_right hb' (show (0:ℝ) ≤ 1 / (N + 1 : ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left h2 hb.le,h3]

private theorem large (x : ℝ) (hx : 4 ≤ x) :
    2 * (curve (x/(x+1)) + 1/(x^4+1)) ≤
      (1+3/x^2) * (drift (x/(x+1)))^2 := by
  have hp : 0 < x := by linarith
  unfold curve drift
  field_simp
  linarith only [hp,sq_nonneg x,show 0 ≤ x^6 by positivity,
    mul_le_mul_of_nonneg_right hx (show 0 ≤ x^3 by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ x^5 by positivity)]

/-- An explicit rate for sharpness of the quadratic inequality, `thm:quad`. -/
theorem quadratic {k : ℕ} (hk : 4 ≤ k) :
    let r := (k:ℝ) / (k+1)
    2 * trial (k^4) r ≤ (1 + 3 / (k:ℝ)^2) * (drift r)^2 := by
  let r := (k:ℝ)/(k+1)
  have hx : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hu : r < 1 := by
    rw [show r = (k:ℝ)/(k+1) from rfl,div_lt_iff₀ (by positivity)]
    linarith
  have h := (pathTrial hr hu (k^4)).2.2.2
  rw [Nat.cast_pow] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (large k hx)

end FiniteCheeger
