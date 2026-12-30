module

public import MayerRatios.PivotDeriv
public import MayerRatios.PivotBlock
public import MayerRatios.FlowFinite

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

/-- Bond differentiation with a uniform bound for the error in the convolution. -/
theorem bondVariation {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {ε : ℝ} (hε : ∀ x, g x - f x ≤ ε) (n : ℕ) :
    ContinuousOn (fun t => raw (blend f g t) (n+1)) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ a : ℝ,
      HasDerivAt (fun s => raw (blend f g s) (n+1)) a t ∧ 0 ≤ a ∧
      let u := raw (blend f g t)
      let B := (mass g - mass f) * (n+2:ℝ) / 2 * convolution u u n
      a ≤ B ∧ B - a ≤ ε * (n+1:ℝ)*(n+2:ℝ)/2 * u (n+1) := by
  obtain ⟨hc,hdiff⟩ := derivative_integral hf hg hfg n
  refine ⟨hc,fun t ht => ?_⟩
  have hu := blend_repulsive hf hg hfg (Set.Ioo_subset_Icc_self ht)
  have hp (x) : 0 ≤ (g-f) x := sub_nonneg.mpr (hfg x)
  have he (x) : (g-f) (-x) = (g-f) x := by simp only [Pi.sub_apply,hg.even,hf.even]
  have hs (x) (hx : blend f g t x = 0) : (g-f) x = 0 := by
    have h := (add_eq_zero_iff_of_nonneg (hf.nonneg x) (mul_nonneg ht.1.le (hp x))).mp hx
    exact (mul_eq_zero.mp h.2).resolve_left ht.1.ne'
  have hi := hg.integrable.sub hf.integrable
  have hm := hg.meas.sub hf.meas
  have hδ : mass (g-f) = mass g - mass f := by
    unfold mass
    exact integral_sub hg.integrable hf.integrable
  have hb := hdiff t ht
  rw [pivot_integral hd hu hm hi hp he hs n] at hb
  let c := convolution (impact (blend f g t) (g-f)) (raw (blend f g t)) n
  have h₁ := loss hd hu hm hi hp hε n
  dsimp only at h₁
  rw [hδ] at h₁
  have hv : (n+2:ℝ) / (2*n.factorial) * (n.factorial*c) = (n+2:ℝ)/2*c := by
    field_simp
  refine ⟨_,hb.congr_deriv hv,mul_nonneg (by positivity) h₁.1,?_⟩
  dsimp only
  refine ⟨(mul_le_mul_of_nonneg_left h₁.2.1 (show 0 ≤ (n+2:ℝ)/2 by positivity)).trans_eq
    (by ring),?_⟩
  unfold c
  linarith only [mul_le_mul_of_nonneg_left h₁.2.2 (show 0 ≤ (n+2:ℝ)/2 by positivity)]

/-- Adding repulsion increases the absolute coefficients and decreases the radius. -/
theorem orderedBonds {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g) :
    raw f ≤ raw g ∧ radius g ≤ radius f := by
  have he (x) : g x - f x ≤ 1 := (sub_le_self _ (hf.nonneg x)).trans (hg.le_one x)
  have h : raw f ≤ raw g := by
    rintro (_|n)
    · simp [raw_zero hf,raw_zero hg]
    obtain ⟨hc,hdiff⟩ := bondVariation hd hf hg hfg he n
    have hm : MonotoneOn (fun t => raw (blend f g t) (n+1)) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
      · rw [interior_Icc]
        intro t ht
        obtain ⟨a,ha,_⟩ := hdiff t ht
        exact ha.differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro t ht
      obtain ⟨a,ha,hp,_⟩ := hdiff t ht
      exact hp.trans_eq ha.deriv.symm
    simpa only [blend_zero,blend_one] using hm (by simp) (by simp) (show (0:ℝ) ≤ 1 from zero_le_one)
  refine ⟨h,series_to_radius hd hf (M := radius g) (radius_pos hg) (fun n => ?_)⟩
  have hp := radius_pos hg
  refine (mul_le_mul_of_nonneg_right ((h n).trans (raw_upper hd hg n)) (by positivity)).trans_eq ?_
  rw [pow_succ,←mul_assoc,←mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_mul]

end
end MayerRatios
