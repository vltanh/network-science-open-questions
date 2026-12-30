module

public import MayerRatios.SwitchInverse
public import MayerRatios.ConcaveTie
public import MayerRatios.BarrierDensity

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- The strip boundary is the zero level of the continuously chosen argument. -/
structure CurveData (κ : Fluid) (u : ℝ → ℝ) : Prop where
  start : 0 < u 0
  phase : ∀ y ∈ Set.Ico 0 Real.pi, Curve.angle 1 κ.τ (u y) y = 0
  cont : ContinuousOn u (Set.Ico 0 Real.pi)
  limit : Tendsto u (𝓝[<] Real.pi) atBot

/-- The continuation from positive activity, with its imaginary part in the first strip. -/
structure Branch (κ : Fluid) (P : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ P (cut r)
  root : ∀ z ∈ cut r, κ.H z (P z) = 0
  strip : ∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi
  real : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re

def closedSide (u : ℝ → ℝ) : Set ℂ :=
  {s | |s.im| < Real.pi ∧ -s.re ≤ u |s.im|}

def imageSide (u : ℝ → ℝ) : Set ℂ :=
  {s | 0 < s.im ∧ s.im < Real.pi ∧ -s.re < u s.im}

def same (κ : Fluid) (s t : ℂ) : Prop := t * κ.β s = s * κ.β t

/-- Excess of a competing root at a negative real activity. -/
def across (κ : Fluid) (d : ℝ) : Prop :=
  ∃ x : ℝ, x < 0 ∧ ∃ s t : ℂ, 0 < s.im ∧ s.im < Real.pi ∧
    κ.H x s = 0 ∧ κ.H x t = 0 ∧ s.re + d < t.re

def overtakes (κ : Fluid) (P : ℂ → ℂ) (d : ℝ) : Prop :=
  ∃ z : ℂ, 0 < z.im ∧ ∃ t : ℂ, κ.H z t = 0 ∧ (P z).re + d < t.re

lemma curve (κ : Fluid) : ∃ u, CurveData κ u := by
  obtain ⟨v,hp,h,hv,ht⟩ := Curve.arc_u κ.law (derivative_threshold κ.law)
  simp only [div_one] at h hv ht
  exact ⟨v,hp,h,hv,ht⟩

lemma principal (κ : Fluid) :
    ∃ P, Branch κ P (radius κ.f) ∧
      ∀ t : ℝ, P (Real.exp t) = (physicalPressure κ.f t:ℂ) := by
  obtain ⟨hf,_⟩ := law_laplace κ
  obtain ⟨P,ha,he,hi,hx⟩ := branch κ.law
  have hr := (activityLaw (by decide) hf).1
  rw [κ.interaction] at hr ⊢
  simp only [div_one] at hi
  refine ⟨P,⟨hr,ha,?_,hi,?_⟩,hx⟩
  · intro z hz
    rw [Fluid.H,κ.numerator,sub_eq_zero]
    exact he z hz
  intro x h
  have hx' := hx (Real.log x)
  rw [Real.exp_log h] at hx'
  rw [hx',Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,(threshold_pressure κ.law _).1⟩

lemma shared (hs : κ.H z s = 0) (ht : κ.H z t = 0) : same κ s t := by
  unfold Fluid.H at hs ht
  unfold same
  linear_combination (κ.β s)*ht - (κ.β t)*hs

lemma same_iff (hn : κ.β s ≠ 0) : same κ s t ↔ κ.H (activity κ s) t = 0 := by
  rw [same,Fluid.H,activity,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff hn]

end
end MayerRatios.Cut
