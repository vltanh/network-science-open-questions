module

public import DimerLimit.Profile
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
open Filter Topology

theorem min_right {f : ℝ → ℝ} {d u : ℝ} (hu : 0 < u)
    (h : ∀ t : ℝ, 0 < t → t < u → f 0 ≤ f t)
    (d0 : HasDerivAt f d 0) : 0 ≤ d := by
  refine ge_of_tendsto d0.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr ht.1).le (sub_nonneg.mpr (h t ht.1 ht.2))

theorem part_deriv (G : Edges V) (y z : Finset V → ℝ) :
    HasDerivAt (fun t : ℝ => total (ensemble G) (fun e => y e + t*z e))
      (∑ M ∈ ensemble G, mass (activity y) M * (∑ e ∈ M, z e)) 0 := by
  apply HasDerivAt.fun_sum (A := fun M t => mass (activity (fun e => y e + t*z e)) M)
  intro M _
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (∑ e ∈ M, z e)).const_add (∑ e ∈ M, y e)).exp
  simpa only [mass_exp,sum_add_distrib,← mul_sum,zero_mul,add_zero,one_mul] using h

theorem press_deriv (G : Edges V) (y z : Finset V → ℝ) :
    HasDerivAt (fun t : ℝ => pressure G (fun e => y e + t*z e))
      (prodSum G (profile (ensemble G) y) z) 0 := by
  have h := (part_deriv G y z).log (total_pos (exists_match G) _).ne'
  rw [average (Subset.refl _)]
  simp only [pressure,law,div_mul_eq_mul_div,← sum_div]
  simpa only [zero_mul,add_zero] using h

theorem cost_deriv (G : Edges V) (x y z : Finset V → ℝ) :
    HasDerivAt (fun t : ℝ => cost G x (fun e => y e + t*z e))
      (prodSum G (profile (ensemble G) y) z - prodSum G x z) 0 := by
  have s : HasDerivAt (fun t : ℝ => prodSum G x (fun e => y e + t*z e))
      (prodSum G x z) 0 := by
    apply HasDerivAt.fun_sum (A := fun e t => x e * (y e + t*z e))
    intro e _
    simpa only [one_mul] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (z e)).const_add (y e)).const_mul (x e))
  exact (press_deriv _ _ _).sub s

theorem cost_cont {I : Type*} (G : Edges V) (c : Finset V → I) (x : Finset V → ℝ) :
    Continuous (fun r : I → ℝ => cost G x (fun e => r (c e))) := by
  apply Continuous.sub
  · apply Continuous.log _ (fun _ => (total_pos (exists_match _) _).ne')
    simp only [total,mass_exp]
    refine continuous_finsetSum _ fun M _ => ?_
    exact Real.continuous_exp.comp (continuous_finsetSum M (fun e _ => continuous_apply (c e)))
  · exact continuous_finsetSum _ (fun e _ => (continuous_apply (c e)).const_mul _)

end DimerLimit
