module

public import MayerRatios.ThresholdDefs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace MayerRatios.Threshold.Residue

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a z P M : ℝ} {G : ℂ → ℂ} {s : ℂ}

def denominator (G : ℂ → ℂ) (z : ℝ) (s : ℂ) := s + (z:ℂ)*G s

def coefficient (G : ℂ → ℂ) (z P : ℝ) := G (-P) / (1 + (z:ℂ)*deriv G (-P))

/-- A simple zero and exclusion of all other zeros in the half-plane. -/
structure Pole (G : ℂ → ℂ) (z P M : ℝ) : Prop where
  pos : 0 < z
  pressure : 0 < P
  root : denominator G z (-P) = 0
  simple : 1 + (z:ℂ)*deriv G (-P) ≠ 0
  unique : ∀ s : ℂ, s.re < M → denominator G z s = 0 → s = -P

lemma eventual_pole (hg : Transform a G) (hM : 0 < M) :
    ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), ∀ P : ℝ, 0 < P → (P:ℂ) = z * G (-P) → Pole G z P M := by
  obtain ⟨C,hC,hb⟩ := hg.bounded M
  have hconv : Convex ℝ {w : ℂ | w.re < M} :=
    convex_halfSpace_lt Complex.reLm.isLinear M
  have hz₁ : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z < 1/C :=
    (eventually_lt_nhds (one_div_pos.mpr hC)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hz₁,self_mem_nhdsWithin] with z hz hz'
  change 0 < z at hz'
  intro P hP he
  have hp : (-(P:ℂ)).re < M := by simpa using (neg_lt_zero.mpr hP).trans hM
  have hr : denominator G z (-P) = 0 := by
    unfold denominator
    rw [← he,neg_add_cancel]
  have hzC := (lt_div_iff₀ hC).mp hz
  refine ⟨hz',hP,hr,?_,?_⟩
  · have hn : ‖(z:ℂ)*deriv G (-P)‖ < 1 := by
      rw [norm_mul,Complex.norm_of_nonneg hz'.le]
      exact (mul_le_mul_of_nonneg_left (hb _ hp.le) hz'.le).trans_lt hzC
    intro e
    rw [eq_neg_of_add_eq_zero_right e,norm_neg,norm_one] at hn
    exact lt_irrefl _ hn
  intro s hs hs'
  by_contra hne
  have he' := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => hg.entire w) (fun w hw => hb w (le_of_lt hw)) hp hs
  have hEq : s - -(P:ℂ) = -(z:ℂ)*(G s - G (-P)) := by
    unfold denominator at hr hs'
    linear_combination hs' - hr
  have hlt : ‖s - -(P:ℂ)‖ < ‖s - -(P:ℂ)‖ := by
    calc
      _ = z * ‖G s - G (-P)‖ := by rw [hEq,norm_mul,norm_neg,Complex.norm_of_nonneg hz'.le]
      _ ≤ z * (C * ‖s - -(P:ℂ)‖) := mul_le_mul_of_nonneg_left he' hz'.le
      _ < _ := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hzC
  exact lt_irrefl _ hlt

def removed (G : ℂ → ℂ) (z P : ℝ) (s : ℂ) :=
  G s / dslope (denominator G z) (-(P:ℂ)) s

/-- The analytic part after subtraction of the principal part at the physical pole. -/
def regular (G : ℂ → ℂ) (z P : ℝ) := dslope (removed G z P) (-(P:ℂ))

private lemma deriv_denominator (hg : Transform a G) (z : ℝ) (s : ℂ) :
    deriv (denominator G z) s = 1 + (z:ℂ)*deriv G s :=
  ((hasDerivAt_id s).add ((hg.entire s).hasDerivAt.const_mul (z:ℂ))).deriv

lemma regular_analytic (hg : Transform a G) (hp : Pole G z P M) (hs : s.re < M) :
    AnalyticAt ℂ (regular G z P) s := by
  have hn : dslope (denominator G z) (-(P:ℂ)) s ≠ 0 := by
    rcases eq_or_ne s (-(P:ℂ)) with rfl|he
    · rw [dslope_same,deriv_denominator hg]
      exact hp.simple
    rw [dslope_of_ne _ he,slope_def_field,hp.root,sub_zero]
    exact div_ne_zero (fun e => he (hp.unique s hs e)) (sub_ne_zero.mpr he)
  have hG := hg.entire.analyticAt s
  have hd : AnalyticAt ℂ (denominator G z) s :=
    analyticAt_id.fun_add (analyticAt_const.fun_mul hG)
  exact (hG.fun_div (hd.dslope _) hn).dslope _

lemma regular_eq (hg : Transform a G) (hp : Pole G z P M) (hn : s ≠ -(P:ℂ)) :
    regular G z P s = G s / denominator G z s - coefficient G z P / (s+P) := by
  have hv : removed G z P (-P) = coefficient G z P := by
    rw [removed,dslope_same,deriv_denominator hg,coefficient]
  rw [regular,dslope_of_ne _ hn,slope_def_field,hv,removed,dslope_of_ne _ hn,
    slope_def_field,hp.root,sub_zero,sub_neg_eq_add,div_div_eq_mul_div,sub_div]
  have hne : s + P ≠ 0 := by simpa using sub_ne_zero.mpr hn
  rw [mul_div_right_comm,mul_div_cancel_right₀ _ hne]

lemma coefficient_real (hg : Transform a G) (z P : ℝ) :
    (coefficient G z P).im = 0 := by
  rw [coefficient,← Complex.ofReal_neg]
  simp [Complex.div_im,hg.real,hg.derivReal,-Complex.ofReal_neg]

lemma regular_real (hg : Transform a G) (hp : Pole G z P M) (x : ℝ) (hx : x ≠ -P) :
    (regular G z P x).im = 0 := by
  have hne : (x:ℂ) ≠ -(P:ℂ) := by simpa [← Complex.ofReal_neg] using hx
  rw [regular_eq hg hp hne]
  simp [Complex.div_im,hg.real,denominator,coefficient_real hg]

end
end MayerRatios.Threshold.Residue
