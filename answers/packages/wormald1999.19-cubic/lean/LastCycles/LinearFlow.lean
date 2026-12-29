module

public import LastCycles.Charges
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}

open intervalIntegral

variable {g p b : ℝ → ℝ} {y K : ℝ}

/-- Solution to Y' = K Y + g, with Y(S) = y. -/
def response (K S y : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  exp (K*x) * (exp (-(K*S))*y + ∫ t in S..x, exp (-(K*t))*g t)

lemma response_value (K S y : ℝ) (g : ℝ → ℝ) : response K S y g S = y := by
  rw [response,integral_same,add_zero,← mul_assoc,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,one_mul]

lemma response_deriv (hg : Continuous g) (K S y x : ℝ) :
    HasDerivAt (response K S y g) (K * response K S y g x + g x) x := by
  have hp : Continuous (fun t => exp (-(K*t))*g t) := by fun_prop
  have hi := integral_hasDerivAt_right (hp.intervalIntegrable S x)
    (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
  have he := ((hasDerivAt_id' x).const_mul K).exp
  apply (he.mul (hi.const_add (exp (-(K*S))*y))).congr_deriv
  unfold response
  rw [← mul_assoc (exp (K*x)) (exp (-(K*x))) _,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  ring

lemma response_cont (hg : Continuous g) (K S y : ℝ) :
    Continuous (response K S y g) :=
  continuous_iff_continuousAt.mpr fun _ => (response_deriv hg _ _ _ _).continuousAt

lemma backward_weight (hg : Continuous g) (K S y : ℝ) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W S = y ∧
      ∀ x, HasDerivAt W (K * W x - g x) x := by
  refine ⟨response K S y (-g),response_cont hg.neg _ _ _,response_value _ _ _ _,?_⟩
  intro x
  rw [sub_eq_add_neg]
  exact response_deriv hg.neg K S y x

lemma weighted_integral (hS : 0 ≤ S) (hp : ContinuousOn p (Set.Icc 0 S))
    (hb : ContinuousOn b (Set.Icc 0 S)) (hg : Continuous g)
    (hd : ∀ x, 0 ≤ x → HasDerivAt p (-K*p x + b x) x)
    {W : ℝ → ℝ} (hw : Continuous W) (hw' : ∀ x, HasDerivAt W (K*W x - g x) x) :
    W S * p S + (∫ t in (0:ℝ)..S, g t * p t) =
      W 0 * p 0 + ∫ t in (0:ℝ)..S, W t * b t := by
  have hi : IntervalIntegrable (fun x => W x * b x) MeasureTheory.volume 0 S :=
    (hw.continuousOn.mul hb).intervalIntegrable_of_Icc hS
  have hj : IntervalIntegrable (fun x => g x * p x) MeasureTheory.volume 0 S :=
    (hg.continuousOn.mul hp).intervalIntegrable_of_Icc hS
  have hh (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) S) :
      HasDerivAt (W*p) ((W x*b x)-(g x*p x)) x := by
    rw [Set.uIcc_of_le hS] at hx
    exact ((hw' x).mul (hd x hx.1)).congr_deriv (by ring)
  have hm := integral_eq_sub_of_hasDerivAt hh (hi.sub hj)
  rw [integral_sub hi hj] at hm
  simp only [Pi.mul_apply] at hm
  linarith

end LastCycles
