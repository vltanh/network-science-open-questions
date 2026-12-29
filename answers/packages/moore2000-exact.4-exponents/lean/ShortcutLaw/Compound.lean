module

public import ShortcutLaw.Invert

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace ShortcutLaw

variable {V : Type}

/-- The compound Poisson kernel satisfies the exponential derivative identity. See `lem:kernel`. -/
theorem derivativeKernel (F : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0) :
    derivative (kernel F c s) = C s * derivative F * kernel F c s := by
  have hz : HasSubst (C s * F) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (C s * F) = 0
    rw [map_mul,hf,mul_zero])
  unfold kernel
  rw [Derivation.leibniz,derivative_subst hz,derivative_exp,Derivation.leibniz]
  simp only [smul_eq_mul,derivative_C]
  ring

/-- Multiplying the rooted mass by size and intensity gives a compound Poisson diagonal coefficient. See `thm:compound`. -/
theorem compound (F T : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0)
    (h : T = X * (kernel F c s).subst T) (n : ℕ) :
    N n * s * mass F T n = coeff (n+1) ((kernel F c s)^(n+1)) := by
  let R := kernel F c s
  have d : derivative (R^(n+1)) =
      C (N n * s) * (derivative F * R^(n+1)) := by
    rw [derivative_pow]
    rw [show derivative R = C s * derivative F * R from derivativeKernel F c s hf]
    simp only [N,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_mul,map_add,
      map_one,map_natCast,pow_succ]
    ring
  have eq := congrArg (coeff n) d
  rw [coeff_derivative,coeff_C_mul,←lagrange T R F h] at eq
  unfold mass N
  unfold N at eq
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  change _ = ((n:ℝ)+1) * coeff (n+1) (R^(n+1))
  rw [mul_comm (coeff _ _)] at eq
  rw [eq]
  ring

/-- A transverse crossing yields the susceptibility pole. See `thm:pole`. -/
theorem pole (χ μ : ℝ → ℝ) (p d : ℝ) (hd : 0 < d) (hc : ContinuousAt χ p)
    (ht : μ p = 1) (hm : HasDerivAt μ d p) :
    Tendsto (fun x => (p-x) * (χ x / (1-μ x))) (𝓝[<] p) (𝓝 (χ p / d)) := by
  have hm' : Tendsto (slope μ p) (𝓝[<] p) (𝓝 d) :=
    hm.tendsto_slope.mono_left (nhdsLT_le_nhdsNE p)
  refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).div hm' hd.ne').congr' ?_
  filter_upwards with x
  rw [Pi.div_apply,slope_def_field,ht]
  change χ x / ((μ x - 1) / (x-p)) = _
  rw [div_div_eq_mul_div,show x-p = -(p-x) by ring,show μ x-1 = -(1-μ x) by ring,
    mul_neg,neg_div_neg_eq]
  ring

end ShortcutLaw
