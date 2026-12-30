module

public import MayerRatios.SoftBounds

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

open Set

namespace Renewal

def cost (f : Space 1 → ℝ) (r : ℝ) (p : ℝ → ℝ) : ℕ → ℝ → ℂ
  | 0, y => Complex.exp (-(r:ℂ)*y) * (1 - (p y : ℂ))
  | j+1, y => Complex.exp (-(r:ℂ)*y) * p y *
      (corr f r j (place f p y) - corr f r j (gap f))

lemma cost_int (hf : Law f) (hp : State f p) (hr : 0 < r) (j : ℕ) :
    IntegrableOn (cost f r p j) (Ici 0) ∧
    (∫ y in Ici (0:ℝ), cost f r p j y) = corr f r j p := by
  have hi : IntegrableOn (cost f r p j) (Icc 0 6) := by
    cases j with
    | zero =>
      have hm : Measurable (cost f r p 0) :=
        (show Continuous (fun y : ℝ => Complex.exp (-(r:ℂ)*y)) by fun_prop).measurable.mul
          (measurable_const.sub hp.meas.complex_ofReal)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [cost,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (hp.le hf hy.1)),← Complex.ofReal_neg,
        ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr (hp.le hf hy.1))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hr.le) hy.1))).trans
        (sub_le_self _ (hp.bounds _ hy.1).1)
    | succ j => exact corr_integrable hf hp _ _
  have h : (Ici (0:ℝ)).indicator (cost f r p j) = (Icc (0:ℝ) 6).indicator (cost f r p j) := by
    funext y
    by_cases h₀ : 0 ≤ y
    · rw [indicator_of_mem (mem_Ici.mpr h₀)]
      by_cases hy : y ≤ 6
      · exact (indicator_of_mem (mem_Icc.mpr ⟨h₀,hy⟩) _).symm
      rw [indicator_of_notMem (fun hh : y ∈ Icc 0 6 => hy hh.2)]
      cases j <;> simp [cost,hp.reset (not_le.mp hy).le,hp.far y (not_le.mp hy).le]
    simp [indicator,mem_Icc,h₀]
  constructor
  · rwa [← integrable_indicator_iff measurableSet_Ici,h,
      integrable_indicator_iff measurableSet_Icc]
  rw [← integral_indicator measurableSet_Ici,h,integral_indicator measurableSet_Icc]
  cases j <;> simp only [corr,cost]

open Finset (range)

def charge (f : Space 1 → ℝ) (r : ℝ) (p : ℝ → ℝ) (n j : ℕ) (y : ℝ) :=
  cost f r p j y * (walk f r (n-j) (gap f) : ℂ)

def residual (f : Space 1 → ℝ) (r : ℝ) (p : ℝ → ℝ) (n : ℕ) (y : ℝ) :=
  Complex.exp (-(r:ℂ)*y) * walk f r n (gap f) -
    ∑ j ∈ range (n+1), charge f r p n j y

lemma integrate (hf : Law f) (hp : State f p) (hr : 0 < r) (n : ℕ) :
    (∫ y in Ici (0:ℝ), residual f r p n y) = (r:ℂ)⁻¹ * walk f r n (gap f) -
      ∑ j ∈ range (n+1), corr f r j p * walk f r (n-j) (gap f) := by
  have hi : IntegrableOn (fun y : ℝ => Complex.exp (-(r:ℂ)*y)) (Ici 0) := by
    have hh := (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0)).ofReal (𝕜 := ℂ)
    simp only [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp]
    exact hh
  have hh : ∀ j ∈ range (n+1), Integrable (charge f r p n j) (volume.restrict (Ici 0)) :=
    fun j _ => (cost_int hf hp hr j).1.mul_const _
  unfold residual
  rw [integral_sub (hi.mul_const _) (integrable_finsetSum _ hh),
    integral_mul_const,integral_finsetSum _ hh]
  have ha : (∫ y : ℝ in Ici 0, Complex.exp (-(r:ℂ)*y)) = (r:ℂ)⁻¹ := by
    simp only [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,
      integral_complex_ofReal,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hr),mul_zero,Real.exp_zero,neg_div_neg_eq,
      one_div,Complex.ofReal_inv]
  rw [ha]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [charge,integral_mul_const,(cost_int hf hp hr j).2]

/-- One insertion of the new leftmost gap after expanding the remaining walk. -/
lemma action (hf : Law f) (hp : State f p) {n : ℕ}
    (ih : ∀ p, State f p → (walk f r (n+1) p : ℂ) = (r:ℂ)⁻¹ * walk f r n (gap f) -
      ∑ j ∈ range (n+1), corr f r j p * walk f r (n-j) (gap f))
    (y : ℝ) (hy : 0 ≤ y) :
    (↑(Real.exp (-r*y) * p y * walk f r (n+1) (place f p y)) : ℂ) =
      residual f r p (n+1) y := by
  have hd : (walk f r (n+1) (place f p y) : ℂ) = walk f r (n+1) (gap f) -
      ∑ j ∈ range (n+1), (corr f r j (place f p y) - corr f r j (gap f)) *
        walk f r (n-j) (gap f) := by
    rw [ih _ (hp.next hf hy),ih _ (gap_state hf)]
    simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,hd,residual]
  rw [Finset.sum_range_succ' (fun j => charge f r p (n+1) j y)]
  simp only [charge,cost,Nat.add_sub_add_right,tsub_zero,mul_assoc,
    ← Finset.mul_sum]
  ring

end Renewal

end
end MayerRatios.Soft
