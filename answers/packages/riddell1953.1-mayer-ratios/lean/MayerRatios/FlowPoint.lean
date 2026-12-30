module

public import MayerRatios.FlowLimit

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped Classical
noncomputable section

namespace Variation

variable {d : ℕ} {f : Space d → ℝ}

/-- A uniform bound for the density derivative below a common lower bound on radii. -/
lemma slope_uniform (hd : 0 < d) (hf : Repulsive f) {x p b : ℝ} (hx : x ∈ Set.Icc 0 p)
    (hpb : p < b) (hbr : b ≤ radius f) :
    slope f x ≤ ∑' n : ℕ, (n+1:ℝ) * (b⁻¹*p)^n := by
  have hp := hx.1.trans hx.2
  have hb := hp.trans_lt hpb
  have hq : b⁻¹*p < 1 := by rwa [← div_eq_inv_mul,div_lt_one hb]
  refine hasSum_le ?_ (slope_sum hd hf hx.1 (hx.2.trans_lt (hpb.trans_le hbr)))
    (geom (by positivity) hq).hasSum
  intro n
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (derivative_bound hd hf ((Real.norm_of_nonneg hx.1).le.trans hx.2) n).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr (radius_pos hf)).le hp)
      (mul_le_mul_of_nonneg_right (inv_anti₀ hb hbr) hp) n) (by positivity)

/-- Subtracting the common linear bound makes each density nonincreasing. -/
lemma tilted_antitone (hd : 0 < d) (hf : Repulsive f) {p b : ℝ}
    (hpb : p < b) (hbr : b ≤ radius f) :
    let M := ∑' n : ℕ, (n+1:ℝ) * (b⁻¹*p)^n
    AntitoneOn (fun x => densityAbs f x - M*x) (Set.Icc 0 p) := by
  intro M
  have hd' (x) (hx : x ∈ Set.Icc (0:ℝ) p) :=
    (density_diff hd hf hx.1 (hx.2.trans_lt (hpb.trans_le hbr))).fun_sub
      ((hasDerivAt_id' x).const_mul M)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => slope f x - M*1)
    (convex_Icc _ _) (fun x hx => (hd' x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd' x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
  rw [mul_one,sub_nonpos]
  exact slope_uniform hd hf (interior_subset hx) hpb hbr

/-- A uniform slope bound cannot persist up to a stationary point of the characteristic. -/
lemma radius_eventually_lt (hd : 0 < d) (hf : Repulsive f) {H a b : ℝ}
    (ha : a ∈ Set.Ioo 0 (radius f)) (hdx : HasDerivAt (shiftedPoint f H) 0 a)
    (hx : StrictMonoOn (shiftedPoint f H) (Set.Icc 0 a)) (hb : shiftedPoint f H a < b)
    (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hl : ∀ y ∈ Set.Ioo 0 a,
      Tendsto (fun j => densityAbs (g j) (shiftedPoint f H y)) atTop (𝓝 (densityAbs f y))) :
    ∀ᶠ j in atTop, radius (g j) < b := by
  by_contra hn
  have hfreq : ∃ᶠ j in atTop, b ≤ radius (g j) :=
    (not_eventually.mp hn).mono fun _ hj => le_of_not_gt hj
  let X := shiftedPoint f H
  let M := ∑' n : ℕ, (n+1:ℝ) * (b⁻¹ * X a)^n
  have hm : Set.MapsTo X (Set.Ioo 0 a) (Set.Icc 0 (X a)) := by
    intro y hy
    exact ⟨mul_nonneg hy.1.le (Real.exp_pos _).le,
      hx.monotoneOn (Set.Ioo_subset_Icc_self hy) ⟨ha.1.le,le_rfl⟩ hy.2.le⟩
  have ht : AntitoneOn (fun y => densityAbs f y - M * X y) (Set.Ioo 0 a) := by
    refine antitoneOn_of_frequently_antitoneOn_of_tendsto (l := atTop)
      (F := fun j y => densityAbs (g j) (X y) - M * X y) ?_ ?_
    · exact hfreq.mono fun j hj => (tilted_antitone hd (hg j) hb hj).comp_MonotoneOn
        (hx.monotoneOn.mono Set.Ioo_subset_Icc_self) hm
    exact fun y hy => (hl y hy).sub tendsto_const_nhds
  have hacc : AccPt a (𝓟 (Set.Ioo 0 a)) := by
    rw [accPt_principal_iff_nhdsWithin,Set.sdiff_singleton_eq_self (by simp),
      nhdsWithin_Ioo_eq_nhdsLT ha.1]
    infer_instance
  have ht' := (density_diff hd hf ha.1.le ha.2).fun_sub (hdx.const_mul M)
  have hnonpos := ht'.hasDerivWithinAt.nonpos_of_antitoneOn hacc ht
  rw [mul_zero,sub_zero] at hnonpos
  exact (zero_lt_one.trans_le (slope_ge hd hf ha.1.le ha.2)).not_ge hnonpos

end Variation

open Variation

/-- Diffuse additions attain the lower bound in the limit. -/
theorem diffuseLimit {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, g j x - f x ≤ ε) :
    Tendsto (fun j => radius (g j)) atTop (𝓝 (limitingRadius f H)) := by
  obtain ⟨a,ha,heq,hdx,hx⟩ := criticalPoint hd hf hH
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun j => ?_),fun b hb => ?_⟩
  · have h := addedMass hd hf (hg j) (hle j)
    rw [hm] at h
    exact hb.trans_le h
  refine radius_eventually_lt hd hf ha hdx hx (heq.trans_lt hb) g hg ?_
  intro y hy
  exact approach hd hf hH g hg hle hm he hy.1 hy.2 ha.2
    (hx (Set.Ioo_subset_Icc_self hy) ⟨ha.1.le,le_rfl⟩ hy.2)

end
end MayerRatios
