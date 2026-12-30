module

public import MayerRatios.ScreenIntegral

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {x y : ℝ}

lemma root_mono (hd : 0 < d) (hf : Repulsive f) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y < (growth f)⁻¹) :
    stepSeries (rooted f) x ≤ stepSeries (rooted f) y :=
  (rooted_has hd hf hx (hxy.trans_lt hy)).1.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n)
      (zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1))
    (rooted_has hd hf (hx.trans hxy) hy).1

/-- The squared avoidance series divided by U is decreasing on a doubling interval. -/
lemma square_mono (hd : 0 < d) (hf : Repulsive f) (hs : Short f) (b : Space d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < (growth f)⁻¹)
    (hrate : ∀ t ∈ Set.Icc x y, 2 * stepSeries (escape f b) t ≤ stepSeries (plain f) t) :
    (stepSeries (avoid f b) y)^2 / stepSeries (rooted f) y ≤
      (stepSeries (avoid f b) x)^2 / stepSeries (rooted f) x := by
  let U := stepSeries (rooted f)
  let V := stepSeries (avoid f b)
  let R := stepSeries (escape f b)
  let L := stepSeries (plain f)
  let F := fun t => V t ^ 2 / U t
  have hdv (t) (ht : t ∈ Set.Icc x y) : ∃ a ≤ 0, HasDerivAt F a t := by
    have h₀ := hx.trans ht.1
    have h₁ := ht.2.trans_lt hy
    have hp : 0 < U t := (rooted_has hd hf h₀ h₁).2
    have hu : HasDerivAt U (L t * U t) t := rooted_deriv hd hf h₀ h₁
    have hv : HasDerivAt V (R t * V t) t := avoid_diff hd hf hs b h₀ h₁
    refine ⟨_,?_,(hv.pow 2).div hu hp.ne'⟩
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hh : 2 * R t ≤ L t := hrate t ht
    simp only [Pi.pow_apply]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (V t)) hp.le)]
  have hm : AntitoneOn F (Set.Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      obtain ⟨_,_,hv⟩ := hdv t ht
      exact hv.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,hv⟩ := hdv t (interior_subset ht)
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,ha,hv⟩ := hdv t (interior_subset ht)
      exact hv.deriv.le.trans ha
  exact hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy

lemma double_ratio (hd : 0 < d) (hf : Repulsive f) (hs : Short f) (b : Space d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < (growth f)⁻¹)
    (hdouble : stepSeries (rooted f) x = stepSeries (rooted f) y / 2)
    (hrate : ∀ t ∈ Set.Icc x y, 2 * stepSeries (escape f b) t ≤ stepSeries (plain f) t) :
    stepSeries (avoid f b) y ≤ 3/4 * stepSeries (rooted f) y := by
  have hm := square_mono hd hf hs b hx hxy hy hrate
  have hux := (rooted_has hd hf hx (hxy.trans_lt hy)).2
  have huy := (rooted_has hd hf (hx.trans hxy) hy).2
  obtain ⟨h₁,h₂⟩ := avoid_range hd hf b hx (hxy.trans_lt hy)
  have ht := hm.trans (show _ ≤ stepSeries (rooted f) x from
    (div_le_iff₀ hux).mpr (by nlinarith only [h₁,h₂]))
  rw [hdouble] at ht
  have h := (div_le_iff₀ huy).mp ht
  by_contra! hn
  nlinarith

lemma double_point (hd : 0 < d) (hf : Repulsive f) (hy₀ : 0 ≤ y) (hy : y < (growth f)⁻¹)
    (hbig : 2 * stepSeries (rooted f) ((growth f)⁻¹/2) ≤ stepSeries (rooted f) y) :
    ∃ x ∈ Set.Icc ((growth f)⁻¹/2) y, stepSeries (rooted f) x = stepSeries (rooted f) y / 2 := by
  have hg : 0 < growth f := Real.exp_pos _
  have hup := (rooted_has hd hf hy₀ hy).2
  have hh : (growth f)⁻¹/2 < (growth f)⁻¹ := half_lt_self (by positivity)
  have he : (growth f)⁻¹/2 ≤ y := by
    by_contra! hs
    linarith only [root_mono hd hf hy₀ hs.le hh,hup,hbig]
  apply intermediate_value_Icc he _ (show _ ∈ Set.Icc
      (stepSeries (rooted f) ((growth f)⁻¹/2)) (stepSeries (rooted f) y) from
      ⟨by linarith,by linarith⟩)
  intro t ht
  exact (rooted_deriv hd hf (le_trans (by positivity) ht.1) (ht.2.trans_lt hy)).continuousAt.continuousWithinAt

end
end MayerRatios.Away
