module

public import MayerRatios.BarrierDomRoot
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace MayerRatios.Barrier.Dominance

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {h p d : ℝ} {z s a q : ℂ}

def removed (h p : ℝ) (z s q : ℂ) :=
  dslope (H h p z) 0 q / dslope (H h p z) s q

/-- The remainder after subtracting the leading exponential and a faster exponential
whose coefficient makes the remainder vanish at length zero. -/
def residual (h p : ℝ) (z s a : ℂ) (L : ℝ) :=
  Z h p L z - amplitude h p z s * Complex.exp (s*L) -
    (1-amplitude h p z s) * Complex.exp (a*L)

/-- Divided differences remove the possible poles at zero and at the dominant root. -/
def regular (h p : ℝ) (z s a q : ℂ) :=
  dslope (removed h p z s) s q - (1-amplitude h p z s) / (q-a)

def rational (h p : ℝ) (z s a q : ℂ) :=
  z / (q * H h p z q) - a / (q*(q-a)) -
    amplitude h p z s * (s-a) / ((q-s)*(q-a))

lemma no_other (hd : Single h p z s d) (hq : d ≤ q.re) (hqs : q ≠ s) :
    H h p z q ≠ 0 := fun e => hqs (hd.unique _ hq e)

lemma regular_analytic (hd : Single h p z s d) (ha : a.re < d) (hq : d ≤ q.re) :
    AnalyticAt ℂ (regular h p z s a) q := by
  have hn : dslope (H h p z) s q ≠ 0 := by
    rcases eq_or_ne q s with rfl|hne
    · rw [dslope_same]
      exact hd.simple
    rw [dslope_of_ne _ hne,slope_def_field,hd.root,sub_zero]
    exact div_ne_zero (no_other hd hq hne) (sub_ne_zero.mpr hne)
  have hh := H_analytic h p z q
  have hr : AnalyticAt ℂ (removed h p z s) q :=
    (hh.dslope 0).fun_div (hh.dslope s) hn
  have hqa : q ≠ a := fun h => (ha.trans_le hq).ne (congrArg Complex.re h.symm)
  exact (hr.dslope s).fun_sub ((analyticAt_const (v := 1-amplitude h p z s)).fun_div
    (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hqa))

private lemma removed_root (hd : Single h p z s d) :
    removed h p z s s = amplitude h p z s := by
  rw [removed,dslope_same,dslope_of_ne _ (root_ne hd.nonzero hd.root),
    slope_def_field,hd.root,H_zero,zero_sub,neg_neg,sub_zero,amplitude,div_mul_eq_div_div]

lemma regular_eq (hd : Single h p z s d) (ha : a.re < d) (hq : d ≤ q.re)
    (hq₀ : q ≠ 0) (hqs : q ≠ s) :
    regular h p z s a q = rational h p z s a q := by
  have hqa : q ≠ a := fun h => (ha.trans_le hq).ne (congrArg Complex.re h.symm)
  have hH := no_other hd hq hqs
  have h₁ := sub_ne_zero.mpr hqs
  have h₂ := sub_ne_zero.mpr hqa
  have he : removed h p z s q = (1/q + z/(q*H h p z q)) * (q-s) := by
    rw [removed,dslope_of_ne _ hq₀,dslope_of_ne _ hqs,slope_def_field,
      slope_def_field,hd.root,H_zero,sub_neg_eq_add,sub_zero,sub_zero]
    field_simp
  rw [regular,dslope_of_ne _ hqs,slope_def_field,removed_root hd,he,rational]
  field_simp
  ring

private def damp (q b : ℂ) (L : ℝ) := Complex.exp ((b-q)*L)

private lemma exponential {b : ℂ} (hb : b.re < q.re) :
    IntegrableOn (damp q b) (Set.Ici 0) ∧
    (∫ L in Set.Ici (0:ℝ), damp q b L) = 1 / (q-b) := by
  have h : (b-q).re < 0 := by rw [Complex.sub_re]; exact sub_neg.mpr hb
  constructor
  · exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_complex_Ioi h 0)
  unfold damp
  rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_complex_Ioi h]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,← neg_sub q b,neg_div_neg_eq]

lemma residual_continuous (hl : Laplace h p) (z s a : ℂ) :
    Continuous (residual h p z s a) := by
  have hc := (hl z).1
  unfold residual
  fun_prop

lemma residual_transform (hl : Laplace h p) (hd : Single h p z s d) (ha : a.re < d)
    (hq : ‖z‖ < q.re) (hs : s.re < q.re) :
    let f := fun L : ℝ => Complex.exp (-q*L) * residual h p z s a L
    IntegrableOn f (Set.Ici 0) ∧ (∫ L in Set.Ici 0, f L) = regular h p z s a q := by
  intro f
  let u := fun L : ℝ => Complex.exp (-q*L) * (Z h p L z - 1)
  let A := amplitude h p z s
  have hq₀ : 0 < q.re := (norm_nonneg _).trans_lt hq
  have hqa := ha.trans (hd.inside.trans hs)
  obtain ⟨hu,hu'⟩ := (hl z).2 q hq
  obtain ⟨h₀,h₀'⟩ := exponential (q := q) (b := 0) (by simpa)
  obtain ⟨h₁,h₁'⟩ := exponential hs
  obtain ⟨h₂,h₂'⟩ := exponential hqa
  have he : f = fun L => u L + damp q 0 L - A * damp q s L - (1-A)*damp q a L := by
    funext L
    have hdamp (b : ℂ) : damp q b L = Complex.exp (-q*L) * Complex.exp (b*L) := by
      rw [damp,← Complex.exp_add]
      congr 1
      ring
    rw [hdamp,hdamp,hdamp,zero_mul,Complex.exp_zero]
    unfold f u residual A
    ring
  have hv : Integrable u (volume.restrict (Set.Ici 0)) := hu
  have hsum : Integrable (fun L => u L + damp q 0 L) (volume.restrict (Set.Ici 0)) := hv.add h₀
  have hs₁ := h₁.const_mul A
  have hs₂ := h₂.const_mul (1-A)
  rw [he]
  refine ⟨(hsum.sub hs₁).sub hs₂,?_⟩
  have hq' : q ≠ 0 := fun h => hq₀.ne (congrArg Complex.re h.symm)
  have hqs : q ≠ s := fun h => hs.ne (congrArg Complex.re h.symm)
  have hqa' : q ≠ a := fun h => hqa.ne (congrArg Complex.re h.symm)
  rw [integral_sub (hsum.sub' hs₁) hs₂,integral_sub hsum hs₁,integral_add hv h₀,
    integral_const_mul,integral_const_mul,h₀',h₁',h₂',
    regular_eq hd ha (hd.inside.trans hs).le hq' hqs]
  unfold u A rational
  rw [hu',sub_zero]
  field_simp [sub_ne_zero.mpr hqs,sub_ne_zero.mpr hqa',no_other hd (hd.inside.trans hs).le hqs]
  ring

end
end MayerRatios.Barrier.Dominance
