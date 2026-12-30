module

public import MayerRatios.SlitArc
public import MayerRatios.SlitReal

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Complex

lemma opening_range {L : ℝ} (hL : 2 < L) : opening L ∈ Set.Icc (3:ℝ) 6 := by
  have hl : 0 < L := by linarith
  have hp := div_pos (Real.exp_pos (-L)) hl
  have hu : Real.exp (-L) / L ≤ 1 := (div_le_one hl).mpr
    ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le)).trans (by linarith))
  unfold opening
  constructor <;> linarith

lemma real_formula {L x : ℝ} (hL : 2 < L) (hx : 1 ≤ x) :
    let p := (L + x) / 3
    let A := Jacobi.numerator (opening L) p
    0 < A ∧ inverseActivity L x = (↑(p / A) : ℂ) := by
  intro p A
  have hl : 0 < L := by linarith
  have hq : 0 < L + x := by linarith
  have hp : 0 < p := div_pos hq (by norm_num)
  have ha : 0 < A := by
    have hw := Jacobi.weight_pos (opening_range hL) hp
    exact lt_of_not_ge fun hn => hw.not_ge (div_nonpos_of_nonpos_of_nonneg hn hp.le)
  refine ⟨ha,?_⟩
  have h : tilt L x = (↑(L*Real.exp (2*L) / (L+x) * A) : ℂ) := by
    have h₁ : -3*p = -(L+x) := by unfold p; ring
    have h₂ : -6*p = -2*(L+x) := by unfold p; ring
    have h₃ : -opening L*p = -opening L /3 * (L+x) := by unfold p; ring
    unfold A Jacobi.numerator
    rw [h₁,h₂,h₃]
    push_cast
    rfl
  rw [inverse_scale,h,← ofReal_div]
  congr 1
  unfold p
  field_simp

lemma real_identity {L : ℝ} (hL : 2 < L)
    {F : ℂ → ℂ} (he : ∀ t : ℝ, F (Real.exp t) = (physicalPressure (shell (opening L)) t : ℂ))
    (x : ℝ) (hx : 1 ≤ x) :
    3 * F (inverseActivity L x) = L + (x:ℂ) := by
  let p := (L + x) / 3
  let A := Jacobi.numerator (opening L) p
  have hp : 0 < p := by unfold p; linarith
  obtain ⟨ha,hz⟩ := real_formula hL hx
  let t := Real.log (p/A)
  have ht : Real.exp t = p/A := Real.exp_log (div_pos hp ha)
  have hg := physical_inverse (opening L) (opening_range hL) t p hp (by
    change p = Real.exp t * A
    rw [ht,div_mul_cancel₀ _ ha.ne'])
  rw [hz,← ht,he,hg]
  unfold p
  push_cast
  ring

end
end MayerRatios.Slit
