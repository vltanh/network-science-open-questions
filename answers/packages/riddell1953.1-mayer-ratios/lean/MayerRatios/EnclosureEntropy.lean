module

public import MayerRatios.CountDeviations

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma change_scale (q : ℝ) {a t n : ℝ} (hr : n/a ≠ 0)
    (hs : t*(a/n-1) ≠ 0) :
    (q/a + 3*Real.log t)/(n/a) - 3*(Real.log t/t)*(t*(a/n-1))
      - 3*Real.log (t*(a/n-1)) = q/n - 3*Real.log (a/n-1) := by
  obtain ⟨hn,ha⟩ := div_ne_zero_iff.mp hr
  have ht := left_ne_zero_of_mul hs
  rw [Real.log_mul ht (right_ne_zero_of_mul hs)]
  field_simp
  ring

private lemma rescaled_gap {a t : ℕ → ℝ} {N : ℕ → ℕ} {y : ℝ}
    (ht : Tendsto t atTop atTop)
    (hn : Tendsto (fun j => shortfall (a j) (t j) (N j)) atTop (𝓝 y)) :
    Tendsto (fun j => (N j : ℝ) / a j) atTop (𝓝 1) ∧
      Tendsto (fun j => t j * (a j / N j - 1)) atTop (𝓝 y) := by
  have hr : Tendsto (fun j => (N j : ℝ) / a j) atTop (𝓝 1) := by
    have h := (hn.div_atTop ht).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    rw [shortfall,mul_div_cancel_left₀ _ hj.ne',sub_sub_cancel]
  refine ⟨hr,?_⟩
  have h := hn.div hr one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_ne one_ne_zero] with j hj
  obtain ⟨hN,ha⟩ := div_ne_zero_iff.mp hj
  dsimp only [shortfall,Pi.div_apply]
  field_simp

/-- Express the entropy at an exact count in terms of the tilted law. -/
theorem entropyFromCount {Q : ℕ → ℕ → ℝ} {a t : ℕ → ℝ} {y γ : ℝ} {N : ℕ → ℕ}
    (hw : ∀ j, Weights (Q j)) (ha : Tendsto a atTop atTop) (ht : Tendsto t atTop atTop)
    (hp : Profiles Q a t γ) (hy : 0 < y)
    (hn : Tendsto (fun j => shortfall (a j) (t j) (N j)) atTop (𝓝 y))
    (hpos : ∀ᶠ j in atTop, 0 < Q j (N j))
    (hl : Tendsto (fun j => Real.log (Q j (N j) * Real.exp (t j) ^ (N j) /
      grand (Q j) (t j)) / a j) atTop (𝓝 (-cost y))) :
    Tendsto (fun j => Real.log (Q j (N j)) / N j - 3 * Real.log (a j / N j - 1))
        atTop (𝓝 (γ - 3*Real.log 3)) := by
  have h₁ := hp 1 zero_lt_one
  simp only [one_mul] at h₁
  have hq : Tendsto (fun j => Real.log (Q j (N j)) / a j + 3*Real.log (t j))
      atTop (𝓝 (-cost y + y + γ - 3)) := by
    refine (((hl.add hn).add h₁).sub_const 3).congr' ?_
    filter_upwards [hpos,ha.eventually (eventually_gt_atTop 0)] with j hj ha'
    dsimp only [shortfall,Pi.add_apply]
    rw [Real.log_div (by positivity) ((hw j).total (t j)).ne',
      Real.log_mul hj.ne' (by positivity),Real.log_pow,Real.log_exp]
    field_simp
    ring
  obtain ⟨hr,hs⟩ := rescaled_gap ht hn
  have hlog : Tendsto (fun j => Real.log (t j) / t j) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using!
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp ht)
  have he := ((hq.div hr one_ne_zero).sub ((hlog.const_mul 3).mul hs)).sub
    ((hs.log hy.ne').const_mul 3)
  rw [show (-cost y + y + γ - 3)/1 - 3*0*y - 3*Real.log y = γ - 3*Real.log 3 by
    rw [cost,Real.log_div hy.ne' (by norm_num)]
    ring] at he
  refine he.congr' ?_
  filter_upwards [hr.eventually_ne one_ne_zero,hs.eventually_ne hy.ne'] with j hj hj'
  exact change_scale _ hj hj'

end
end MayerRatios.Counts
