module

public import ReceiverTest.Poisson

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private def trap (u : ℝ) := (u + u/(1+u))/2 - Real.log (1+u)

private lemma trap_deriv (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt trap (u^2/(2*(1+u)^2)) u := by
  have hp : 0 < 1+u := by positivity
  have h := hasDerivAt_id' u
  convert (((h.add (h.div (h.const_add 1) hp.ne')).div_const 2).sub
    ((h.const_add 1).log hp.ne')) using 1
  · funext z; simp [trap,div_eq_mul_inv]
  · field_simp; ring

private lemma gain (f f' : ℝ → ℝ) (h : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (h' : ∀ t, 0 ≤ t → 0 ≤ f' t) {u : ℝ} (hu : 0 ≤ u) : f 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) ?_ (f' := f') ?_ ?_
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => h' t (interior_subset ht)
  exact hmono (Set.mem_Ici.mpr le_rfl) hu hu

private lemma trap_bounds (u : ℝ) (hu : 0 ≤ u) :
    u^3/(6*(1+u)^2) ≤ trap u ∧ trap u ≤ u^3/(6*(1+u)) := by
  let f := fun t => trap t - t^3/(6*(1+t)^2)
  let g := fun t => t^3/(6*(1+t)) - trap t
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^3/(3*(1+t)^3)) t := by
    have h := hasDerivAt_id' t
    convert ((trap_deriv t ht).sub ((h.pow 3).div
      (((h.const_add 1).pow 2).const_mul 6) (by change 6*(1+t)^2 ≠ (0:ℝ); positivity))) using 1
    norm_num
    field_simp
    ring
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (t^3/(3*(1+t)^2)) t := by
    have h := hasDerivAt_id' t
    convert (((h.pow 3).div ((h.const_add 1).const_mul 6)
      (by positivity)).sub (trap_deriv t ht)) using 1
    norm_num
    field_simp
    ring
  have h₁ := gain f (fun t => t^3/(3*(1+t)^3)) hf (fun _ ht => by positivity) hu
  have h₂ := gain g (fun t => t^3/(3*(1+t)^2)) hg (fun _ ht => by positivity) hu
  have hz : trap 0 = 0 := by simp [trap]
  simpa [f,g,hz,sub_nonneg] using And.intro h₁ h₂

lemma trapezoidError (u : ℝ) (hu : 0 ≤ u) :
    |(u + u/(1+u))/2 - Real.log (1+u)| ≤ u^3/(6*(1+u)) := by
  have ht := trap_bounds u hu
  have hn : 0 ≤ trap u := le_trans (by positivity) ht.1
  change |trap u| ≤ _
  rw [abs_of_nonneg hn]
  exact ht.2

def logStep (k : ℕ) := Real.log ((k:ℝ)+2) - Real.log ((k:ℝ)+1)
def trapError (k : ℕ) :=
  (1/((k:ℝ)+1) + 1/((k:ℝ)+2))/2 - logStep k

private lemma trap_translate (k : ℕ) : trapError k = trap (1 / ((k:ℝ)+1)) := by
  have hx : 0 < (k:ℝ)+1 := by positivity
  have hy : 0 < (k:ℝ)+2 := by positivity
  rw [trapError,trap,logStep,show 1+1/((k:ℝ)+1) = ((k:ℝ)+2)/(k+1) by field_simp; ring,
    Real.log_div hy.ne' hx.ne']
  field_simp

lemma trap_nonneg (k : ℕ) : 0 ≤ trapError k := by
  rw [trap_translate]
  exact le_trans (by positivity) (trap_bounds _ (by positivity)).1

def errorCoeff (k : ℕ) :=
  ((k:ℝ)+1)*(k+2)*(k+3)*(k+4)*trapError k - (k+4)/6

lemma coeff_bounds (k : ℕ) : 0 ≤ errorCoeff k ∧ errorCoeff k ≤ 4/3 := by
  have bounds (x : ℝ) (hx : 1 ≤ x) :
      let y := x*(x+1)*(x+2)*(x+3)*trap (1/x) - (x+3)/6
      0 ≤ y ∧ y ≤ 4/3 := by
    have hp : 0 < x := by linarith
    have h₁ : 1/x^3/(6*((x+1)/x)^2) ≤ trap (1/x) := by
      simpa only [div_pow,one_pow,show 1 + 1/x = (x+1)/x by field_simp]
        using (trap_bounds (1/x) (by positivity)).1
    have h₂ : trap (1/x) ≤ 1/x^3/(6*((x+1)/x)) := by
      simpa only [div_pow,one_pow,show 1 + 1/x = (x+1)/x by field_simp]
        using (trap_bounds (1/x) (by positivity)).2
    dsimp only
    have hc : 0 < x*(x+1)*(x+2)*(x+3) := by positivity
    constructor
    · apply sub_nonneg.mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hc.le)
      field_simp
      linarith
    · apply le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h₂ hc.le) _)
      field_simp
      linarith
  have h := bounds ((k:ℝ)+1) (by simp)
  simpa only [errorCoeff,trap_translate,add_assoc,show (1:ℝ)+1=2 by norm_num,
    show (1:ℝ)+2=3 by norm_num,show (1:ℝ)+3=4 by norm_num] using h

end ReceiverTest
