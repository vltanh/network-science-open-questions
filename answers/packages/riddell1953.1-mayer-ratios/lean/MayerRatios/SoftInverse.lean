module

public import MayerRatios.SoftInverseIterate

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi Metric

variable {f : Space 1 → ℝ} {s : ℂ} {r M b N δ η : ℝ} {U : Set ℂ}

/-- Cauchy's estimate converts the error on a disk into a derivative bound at its centre. -/
lemma Inverse.Bounds.deriv_error (h : Inverse.Bounds b M δ N η U)
    (hc : Control b M δ f) (ho : IsOpen U) (hr : 0 < r) (hd : closedBall s r ⊆ U) :
    ‖deriv (Inverse.limit b f) s - deriv (change b) s‖ ≤ η / r := by
  have ha := h.analytic hc ho
  have hb : AnalyticOnNhd ℂ (change b) U := fun _ ht => h.change_analytic ht
  have hs := hd (mem_closedBall_self hr.le)
  rw [← deriv_sub (ha s hs).differentiableAt (hb s hs).differentiableAt]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((ha.differentiableOn.sub hb.differentiableOn).diffContOnCl_ball hd)
    (fun _ ht => h.error hc (hd (sphere_subset_closedBall ht)))

/-- Iteration from zero gives the local inverse uniformly on compact sets
where the hard shell numerator does not vanish. -/
theorem invert (b : ℝ) {K : Set ℂ} (hK : IsCompact K) (hn : ∀ s ∈ K, factor b s ≠ 0)
    {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ M : ℝ, R < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ f, Control b M δ f →
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A K ∧
      (∀ s ∈ K, s = A s * kernel f s (A s)) ∧
      (∀ s ∈ K, ∀ z : ℂ, ‖z‖ ≤ R → s = z * kernel f s z → A s = z) ∧
      (∀ x : ℝ, (x:ℂ) ∈ K → (A x).im = 0) ∧
      (∀ s ∈ K, ‖A s - change b s‖ < ε ∧ ‖deriv A s - deriv (change b) s‖ < ε) := by
  have ha : Continuous (factor b) := continuous_iff_continuousAt.mpr
    fun s => (analytic_factor b s).continuousAt
  have ho : IsOpen {s | factor b s ≠ 0} := isOpen_ne_fun ha continuous_const
  obtain ⟨t,ht,ht'⟩ := hK.exists_cthickening_subset_open ho (fun s hs => hn s hs)
  let U := thickening t K
  have ho' : IsOpen U := isOpen_thickening
  have hu : K ⊆ U := self_subset_thickening ht K
  let r := t/2
  have hr : 0 < r := half_pos ht
  let η := min (1/2) (min (ε/2) (ε*r/2))
  have hη : 0 < η := by unfold η; positivity
  have he₁ : η < ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self he)
  have he₂ : η / r < ε := (div_lt_iff₀ hr).mpr
    (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (mul_pos he hr)))
  obtain ⟨N,hN,M,hM,δ,hδ,h⟩ := Inverse.parameters (b := b) hK.cthickening
    (fun _ hs => ht' hs) (thickening_subset_cthickening t K) hR hη (min_le_left _ _)
  refine ⟨M,hM,δ,hδ,?_⟩
  intro f hc
  refine ⟨Inverse.limit b f,fun s hs => h.analytic hc ho' s (hu hs),?_,?_,?_,?_⟩
  · exact fun s hs => (Inverse.step_iff (h.ne s (hu hs))).mp (h.fixed hc (hu hs))
  · exact fun _ hs _ hz => h.unique hc (hu hs) (hz.trans hN.le)
  · exact fun _ hx => h.limit_real hc (hu hx)
  intro s hs
  have hd : closedBall s r ⊆ U :=
    (closedBall_subset_cthickening hs r).trans
      (cthickening_subset_thickening' ht (half_lt_self ht) K)
  exact ⟨(h.error hc (hu hs)).trans_lt he₁,(h.deriv_error hc ho' hr hd).trans_lt he₂⟩

end
end MayerRatios.Soft
