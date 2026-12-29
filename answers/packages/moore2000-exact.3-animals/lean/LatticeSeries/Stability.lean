module

public import LatticeSeries.Curvature

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace LatticeSeries

variable {V : Type}

/-- The residual above the largest survival root bounds the error in its square. See `thm:stability`. -/
theorem stability (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (g u : ℝ) (hg : extremal (mix J w t) g)
    (hgu : g ≤ u) (hu : u ≤ 1) :
    u^2 - g^2 ≤ 4 * (u - mix J w t u) := by
  let G (x : ℝ) := x - mix J w t x - x^2 / 4
  have der (x : ℝ) : HasDerivAt G (1 - rate J w t x - x/2) x := by
    have a := (hasDerivAt_id' x).sub (diff J w t x)
    have b := ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).div_const 4
    convert a.sub b using 1
    · funext y
      simp only [G,pow_two,Pi.sub_apply]
    · ring
  have mono : MonotoneOn G (Set.Icc g u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc g u)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(der x).deriv]
    have xp := hg.1.1.trans_lt hx.1
    have xl := hx.2.le.trans hu
    have f := hg.2.2 x ⟨hx.1,xl⟩
    have b := curvature J w t hw ht h x xp.le
    have c := mul_nonneg (sub_nonneg.mpr f)
      (show 0 ≤ 2 - x - mix J w t x by linarith)
    apply nonneg_of_mul_nonneg_right _ xp
    nlinarith only [b,c]
  have e := mono (Set.left_mem_Icc.mpr hgu) (Set.right_mem_Icc.mpr hgu) hgu
  unfold G at e
  rw [hg.2.1] at e
  linarith

/-- Killing and capping the tail give a uniform error certificate. See `thm:error`. -/
theorem error (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (g u r b : ℝ) (hg : extremal (mix J w t) g)
    (hgu : g ≤ u) (hu : u ≤ 1)
    (he : u = mix J w t u + r * Real.exp (-(b*u))) :
    (u-g)^2 ≤ 4 * r * Real.exp (-(b*u)) := by
  have h₁ := stability J w t hw ht h g u hg hgu hu
  have h₂ := mul_nonneg hg.1.1 (sub_nonneg.mpr hgu)
  nlinarith only [h₁,h₂,he]

end LatticeSeries
