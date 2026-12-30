module

public import MayerRatios.SoftBranch
public import MayerRatios.SoftControl
public import MayerRatios.SoftInverse

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

variable {x R ε : ℝ}

lemma shell_pos (hb : 3 ≤ b) (hx : 0 ≤ x) : 0 < numerator b x := by
  have hh := Real.exp_le_exp.mpr (show -b*x ≤ -3*x by nlinarith)
  exact sub_pos.mpr (hh.trans_lt (lt_add_of_pos_right _ (Real.exp_pos _)))

lemma axis_ne (hb : 3 ≤ b) (z : ℂ) (hz : z ∈ axis R) : factor b z ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [factor_real,Complex.ofReal_ne_zero]
  exact (shell_pos hb hx.1).ne'

lemma shell_slope (hb : 3 ≤ b) (hx : 0 ≤ x) : 0 < (deriv (change b) x).re := by
  have hn := shell_pos hb hx
  have hu : factor b x ≠ 0 := by rw [factor_real,Complex.ofReal_ne_zero]; exact hn.ne'
  have hd := (hasDerivAt_id' (x:ℂ)).div (factor_deriv b x) hu
  rw [show deriv (change b) x = _ from hd.deriv,one_mul,factor_real,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]
  apply div_pos _ (sq_pos_of_pos hn)
  rcases hx.eq_or_lt with he|he
  · simpa [← he] using hn
  exact positive_change hb he

lemma slope_margin (hb : 3 ≤ b) (hr : 1 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Icc (0:ℝ) R, ε ≤ (deriv (change b) x).re := by
  have ha : AnalyticOnNhd ℂ (change b) (axis R) :=
    fun z hz => analyticAt_id.div (analytic_factor _ _) (axis_ne hb z hz)
  have hc : ContinuousOn (fun x : ℝ => (deriv (change b) x).re) (Set.Icc (0:ℝ) R) :=
    Complex.continuous_re.comp_continuousOn (ha.deriv.continuousOn.comp
      Complex.continuous_ofReal.continuousOn (Set.mapsTo_image _ _))
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one.trans hr)) hc
  exact ⟨_,shell_slope hb hx.1,fun _ hy => hm hy⟩

lemma inverse_on_compact (hb : b ∈ Set.Icc (3:ℝ) 6) (hr : 1 ≤ R) (he : 0 < ε)
    {K : Set ℂ} (hk : IsCompact K) (hn : ∀ s ∈ K, factor b s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ →
      ∃ A, RealInverse f A R ∧ AnalyticOnNhd ℂ A K ∧
        (∀ s ∈ K, ‖A s - change b s‖ < ε ∧ ‖deriv A s - deriv (change b) s‖ < ε) := by
  obtain ⟨d,hd,hx⟩ := slope_margin hb.1 hr
  have hi : IsCompact (axis R) := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨M,hM,η,hη,hi'⟩ := invert b (hi.union hk)
    (fun z hz => hz.elim (axis_ne hb.1 z) (hn z)) hr (lt_min he hd)
  obtain ⟨δ,hδ,hc⟩ := control hb (hr.trans hM.le) hη
  refine ⟨δ,hδ,fun f hf h => ?_⟩
  obtain ⟨A,ha,_,hu,hir,he'⟩ := hi' _ (hc f hf h)
  refine ⟨A,?_,ha.mono Set.subset_union_right,?_⟩
  · refine RealInverse.of_control hf (hc f hf h) hM (ha.mono Set.subset_union_left) ?_
      (fun x hx => hir x (.inl ⟨x,hx,rfl⟩)) (fun _ hs => hu _ (.inl hs))
    intro x hxx
    have h₁ := (he' _ (Or.inl ⟨x,hxx,rfl⟩)).2.trans_le (min_le_right _ _)
    have h₂ := Complex.re_le_norm (deriv (change b) x - deriv A x)
    rw [Complex.sub_re,norm_sub_rev] at h₂
    linarith [hx x hxx]
  intro s hs
  exact ⟨(he' s (.inr hs)).1.trans_le (min_le_left _ _),
    (he' s (.inr hs)).2.trans_le (min_le_left _ _)⟩

end
end MayerRatios.Soft
