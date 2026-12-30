module

public import MayerRatios.SmoothDefs
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical ContDiff
noncomputable section

namespace Pair

variable {u : Jets} {c d : ℝ}

lemma apply (u : Jets) (c d : ℝ) (n : ℕ) (x : ℝ) :
    rescale u c d n x = d^(n+1) * u n (1+d*(x-c)) := rfl

lemma support (hu : Density u) (hd : 0 < d) (n : ℕ) (x : ℝ)
    (hx : x ∉ Set.Icc c (c+1/d)) : rescale u c d n x = 0 := by
  have he : 1+d*(x-c) ∉ Set.Icc (1:ℝ) 2 := by
    intro hw
    apply hx
    have h₁ : 0 ≤ x-c := nonneg_of_mul_nonneg_right (by linarith [hw.1] : 0 ≤ d*(x-c)) hd
    have h₂ : x-c ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith [hw.2])
    exact ⟨by linarith,by linarith⟩
  rw [apply,hu.support n _ he,mul_zero]

lemma mass (hu : Density u) (c : ℝ) (hd : 0 < d) :
    (∫ x, rescale u c d 0 x) = 1 := by
  simp only [apply,zero_add,pow_one]
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => u 0 (1+d*x)) c,
    Measure.integral_comp_mul_left (fun x => u 0 (1+x)) d,
    integral_add_left_eq_self (u 0) 1,hu.mass,smul_eq_mul,mul_one,
    abs_of_pos (inv_pos.mpr hd),mul_inv_cancel₀ hd.ne']

lemma derivative (hu : Density u) (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (rescale u c d n) (rescale u c d (n+1) x) x := by
  have ht : HasDerivAt (fun y => 1+d*(y-c)) d x := by
    simpa only [id,mul_one] using ((((hasDerivAt_id x).sub_const c).const_mul d).const_add 1)
  have hs := ((hu.slope n _).comp x ht).const_mul (d^(n+1))
  rw [apply,pow_succ]
  rw [mul_assoc, mul_comm d]
  exact hs

end Pair

/-- The rescaled copies have unit mass, preserve smoothness and have narrow supports. -/
theorem rescaled {u : Jets} (hu : Density u) {c d : ℝ}
    (hc : 1 ≤ c) (hd : 0 < d) (he : c+1/d ≤ 2) :
    Density (rescale u c d) ∧ Located (rescale u c d) c (c+1/d) := by
  refine ⟨⟨fun x => ?_,fun n x hx => ?_,Pair.mass hu c hd,Pair.derivative hu c d⟩,
    Pair.support hu hd 0⟩
  · rw [Pair.apply]
    exact mul_nonneg (by positivity) (hu.nonneg _)
  · exact Pair.support hu hd n x (fun hy => hx ⟨hc.trans hy.1,hy.2.trans he⟩)

end
end MayerRatios.Sector.Smooth
