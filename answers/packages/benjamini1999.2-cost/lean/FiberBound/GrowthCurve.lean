module

public import FiberBound.Quiet
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Growth

open Real

/-- Probability contribution of a direction of relative overlap x up to time u. -/
def factor (x u : ℝ) : ℝ := x/(2-x) * (1-exp (-(2-x)*u))

lemma factor_deriv {x : ℝ} (hx : x ≤ 1) (u : ℝ) :
    HasDerivAt (factor x) (x * exp (-(2-x)*u)) u := by
  refine ((((hasDerivAt_id' u).const_mul (-(2-x))).exp.const_sub 1).const_mul
    (x/(2-x))).congr_deriv ?_
  have h : 0 < 2-x := by linarith
  field_simp

lemma tangent {x z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    (z + x*(z-x)*u) * exp (-(2-x)*u) ≤ z * exp (-(2-z)*u) := by
  have h : z + x*(z-x)*u ≤ z * exp ((z-x)*u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hz)
    nlinarith only [mul_nonneg (sq_nonneg (z-x)) hu]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←exp_add,show (z-x)*u + -(2-x)*u = -(2-z)*u by ring]

/-- Jensen's inequality for the arrival rates, integrated up to the cutoff. -/
lemma factor_sum {I : Type} (S : Finset I) (z : I → ℝ) (x u : ℝ)
    (hu : 0 ≤ u) (hz : ∀ s ∈ S, 0 ≤ z s) (hz' : ∀ s ∈ S, z s ≤ 1)
    (hx : x ≤ 1) (hm : ∑ s ∈ S, z s = S.card*x) :
    S.card * factor x u ≤ ∑ s ∈ S, factor (z s) u := by
  let f (t : ℝ) := (∑ s ∈ S, factor (z s) t) - S.card * factor x t
  let f' (t : ℝ) := (∑ s ∈ S, z s * exp (-(2-z s)*t)) -
    S.card * (x * exp (-(2-x)*t))
  have hf (t : ℝ) : HasDerivAt f (f' t) t :=
    (HasDerivAt.fun_sum (A := fun s => factor (z s))
      (fun s hs => factor_deriv (hz' s hs) t)).sub ((factor_deriv hx t).const_mul _)
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f' t := by
    apply sub_nonneg.mpr
    refine le_trans ?_ (sum_le_sum fun s hs => tangent (x := x) (hz s hs) ht)
    rw [←sum_mul,sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hm]
    simp [mul_assoc]
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => hp t (interior_subset ht))
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  rw [show f 0 = 0 by simp [f,factor]] at h
  exact sub_nonneg.mp h

/-- The profile at degree d, finite mean degree a and time u. -/
def curve (d a u : ℝ) : ℝ :=
  d*a/(2*d-a)*(1 - exp (-(2-a/d)*u)) + 2*exp (-u)

lemma curve_eq {d : ℝ} (hd : 0 < d) (a u : ℝ) :
    curve d a u = d * factor (a/d) u + 2 * exp (-u) := by
  unfold curve factor
  rw [show 2-a/d = (2*d-a)/d by field_simp,
    div_div_div_cancel_right₀ hd.ne', ←mul_assoc, ←mul_div_assoc]

lemma curve_deriv {a d : ℝ} (hd : 0 < d) (had : a < d) (x : ℝ) :
    HasDerivAt (curve d a) ((a-2*exp (x*(1-a/d)))*exp (-(2-a/d)*x)) x := by
  have h := ((factor_deriv ((div_lt_one hd).mpr had).le x).const_mul d).add
    (((hasDerivAt_id' x).neg.exp).const_mul 2)
  rw [show curve d a = (fun x => d * factor (a/d) x) + (fun x => 2 * exp (-x)) by
    funext y; exact curve_eq hd a y]
  refine h.congr_deriv ?_
  have he : exp (x*(1-a/d)) * exp (-(2-a/d)*x) = exp (-x) := by
    rw [←exp_add,show x*(1-a/d) + -(2-a/d)*x = -x by ring]
  rw [←mul_assoc,mul_div_cancel₀ _ hd.ne',sub_mul,mul_assoc,he]
  simp only [Pi.neg_apply]
  ring

/-- The profile has a unique maximum, attained at a nonnegative cutoff. -/
lemma curve_maximum {a d : ℝ} (ha : 2 ≤ a) (had : a < d) :
    let t := log (a/2) / (1-a/d)
    0 ≤ t ∧ ∀ u : ℝ, u ≠ t → curve d a u < curve d a t := by
  intro t
  have hd : 0 < d := by linarith
  have hβ : 0 < 1-a/d := sub_pos.mpr ((div_lt_one hd).mpr had)
  have ha' : 0 < a/2 := by linarith
  have hc : Continuous (curve d a) := continuous_iff_continuousAt.mpr
    (fun x => (curve_deriv hd had x).continuousAt)
  refine ⟨div_nonneg (log_nonneg (by linarith)) hβ.le,fun u hu => ?_⟩
  rcases lt_or_gt_of_ne hu with h|h
  · have hm : StrictMonoOn (curve d a) (Set.Iic t) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic _) hc.continuousOn
        (fun x _ => (curve_deriv hd had x).hasDerivWithinAt) ?_
      rw [interior_Iic]
      intro x hx
      apply mul_pos _ (exp_pos _)
      have h' := (lt_log_iff_exp_lt ha').mp ((lt_div_iff₀ hβ).mp (Set.mem_Iio.mp hx))
      linarith
    exact hm (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h
  · have hm : StrictAntiOn (curve d a) (Set.Ici t) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _) hc.continuousOn
        (fun x _ => (curve_deriv hd had x).hasDerivWithinAt) ?_
      rw [interior_Ici]
      intro x hx
      apply mul_neg_of_neg_of_pos _ (exp_pos _)
      have h' := (log_lt_iff_lt_exp ha').mp ((div_lt_iff₀ hβ).mp (Set.mem_Ioi.mp hx))
      linarith
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

lemma curve_optimum {a d : ℝ} (ha : 2 ≤ a) (had : a < d) :
    let β := 1-a/d
    curve d a (log (a/2) / β) =
      d*a/(2*d-a) + 2*β/(1+β)*exp (-log (a/2) / β) := by
  intro β
  have ha' : 0 < a := by linarith
  have hd : 0 < d := ha'.trans had
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hd).mpr had)
  have h : -(2-a/d)*(log (a/2)/β) = -log (a/2)/β - log (a/2) := by
    rw [show 2-a/d = 1+β by unfold β; ring]
    field_simp
    ring
  have hc : d*a/(2*d-a) = a/(1+β) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]
    unfold β
    field_simp
    ring
  rw [curve,h,exp_sub,exp_log (by positivity),←neg_div,hc]
  field_simp
  ring

end FiberBound.Growth
