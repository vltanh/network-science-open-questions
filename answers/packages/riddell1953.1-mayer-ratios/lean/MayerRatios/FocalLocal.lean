module

public import MayerRatios.FocalLocalDisk
public import MayerRatios.FocalLocalSquare

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

/-- A simple zero survives a small holomorphic perturbation on a single disk. -/
theorem simpleStable {G : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ G c)
    (h : G c = 0) (hd : deriv G c ≠ 0) {V : Set ℂ} (hv : V ∈ 𝓝 c) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ closedBall c r ⊆ V ∧
      ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall c r) →
        (∀ w ∈ closedBall c r, ‖F w - G w‖ < ε) →
        ∃ t ∈ closedBall c r, F t = 0 ∧ deriv F t ≠ 0 := by
  obtain ⟨r,hr,hV,hG,h₁,m,hm,h₂⟩ := Disk.choose_disk ha hd hv
  let ε := min (m/3) (‖deriv G c‖/2 * (r/2))
  have he : 0 < ε := lt_min (by positivity)
    (mul_pos (half_pos (norm_pos_iff.mpr hd)) (half_pos hr))
  have hs : closedBall c (r/2) ⊆ closedBall c r := closedBall_subset_closedBall (half_le_self hr.le)
  refine ⟨r,ε,hr,he,hV,?_⟩
  intro F hf hclose
  have hb (w : ℂ) (hw : w ∈ sphere c (r/2)) : ‖F w - G w‖ < ‖G w‖ / 3 := by
    have hm' : ε ≤ m/3 := min_le_left _ _
    exact (hclose w (hs (sphere_subset_closedBall hw))).trans_le
      (hm'.trans (div_le_div_of_nonneg_right (h₂ w hw) (by norm_num)))
  obtain ⟨t,ht',hz⟩ := Disk.zero_inside (half_pos hr) (hG.mono hs) h (hf.mono hs) hb
  have ht := ball_subset_closedBall ht'
  refine ⟨t,hs ht,hz,?_⟩
  have he' : ε / (r/2) ≤ ‖deriv G c‖/2 := (div_le_iff₀ (half_pos hr)).mpr (min_le_right _ _)
  have hl := (Disk.derivative_error hr hG hf hclose ht).trans he'
  intro hd'
  rw [hd',zero_sub,norm_neg] at hl
  exact (h₁ t (hs ht)).not_ge hl

/-- At a simple critical point the inverse has a square-root coordinate. -/
theorem coordinate {A : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ A c)
    (hd : deriv A c = 0) (h₂ : deriv (deriv A) c ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u c ∧ u c = 0 ∧ deriv u c ≠ 0 ∧
      ∀ᶠ s in 𝓝 c, A s = A c + u s ^ 2 := by
  let H := dslope (dslope A c) c
  have hH : AnalyticAt ℂ H c := (ha.dslope c).dslope c
  have hn : H c ≠ 0 := by
    intro h
    apply h₂
    rw [Square.value ha]
    exact mul_eq_zero.mpr (Or.inr h)
  obtain ⟨B,hB,hB₀,he⟩ := Square.local_root hH hn
  refine ⟨fun s => (s-c) * B s,(analyticAt_id.sub analyticAt_const).mul hB,by simp,?_,?_⟩
  · have hu := (((hasDerivAt_id' c).sub_const c).mul hB.differentiableAt.hasDerivAt).deriv
    exact hu.trans_ne (by simpa using hB₀)
  filter_upwards [he] with s hs
  rw [mul_pow,hs]
  exact Square.factor hd s

end
end MayerRatios.Focal
