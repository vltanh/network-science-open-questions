module

public import RankTilt.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

section Law

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem partition_pos (F : Ω → ℝ) (b : ℝ) : 0 < partition F b :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem tilted_pos (F : Ω → ℝ) (b : ℝ) (x : Ω) : 0 < tilted F b x :=
  div_pos (Real.exp_pos _) (partition_pos _ _)

theorem tilted_sum (F : Ω → ℝ) (b : ℝ) : (∑ x, tilted F b x) = 1 := by
  simp only [tilted, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (partition_pos F b).ne'

theorem tilted_continuous (F : Ω → ℝ) (x : Ω) : Continuous fun b => tilted F b x := by
  have h (z : Ω) : Continuous fun b => Real.exp (b * F z) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hp : Continuous (partition F) := continuous_finsetSum _ fun i _ => h i
  exact (h x).div hp (fun b => (partition_pos _ _).ne')

theorem log_partition_deriv (F : Ω → ℝ) (b : ℝ) :
    HasDerivAt (fun a => Real.log (partition F a)) (mean F b F) b := by
  have hf (i : Ω) : HasDerivAt (fun a => Real.exp (a * F i)) (Real.exp (b * F i) * F i) b := by
    simpa using ((hasDerivAt_id' b).mul_const (F i)).exp
  have hp : HasDerivAt (partition F) (∑ i, Real.exp (b * F i) * F i) b :=
    HasDerivAt.fun_sum (A := fun i a => Real.exp (a * F i)) (fun i _ => hf i)
  refine (hp.log (partition_pos _ _).ne').congr_deriv ?_
  simp only [mean, tilted, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Law

/-- Integrate a bounded error in the linear drift of a finite exponential tilt. -/
theorem integrateDrift {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (L V ε : ℝ)
    (h : ∀ b ∈ Set.Ioo (0:ℝ) 1, |mean F b F - (L+b*V)| ≤ ε) :
    |Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) - (L + V/2)| ≤ ε := by
  let f (b : ℝ) := Real.log (partition F b) - (b*L+b^2*(V/2))
  let g (b : ℝ) := mean F b F - (L+b*V)
  have hd (b : ℝ) : HasDerivAt f (g b) b := by
    refine ((log_partition_deriv F b).fun_sub (((hasDerivAt_id' b).mul_const L).fun_add
      ((hasDerivAt_pow 2 b).mul_const (V/2)))).congr_deriv ?_
    unfold g
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun b => (hd b).continuousAt)
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc.continuousOn (fun b _ => hd b)
  have hh : |g x| ≤ ε := h x hx
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < (∑ x, Real.exp (F x)) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [hg] at hh
  rw [Real.log_div hp.ne' hn.ne']
  simpa [f, partition, sub_right_comm] using hh

end RankTilt
