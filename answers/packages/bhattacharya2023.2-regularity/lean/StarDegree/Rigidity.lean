module

public import StarDegree.Bounds

@[expose] public section
open MeasureTheory Filter Set Function Topology
open scoped Classical
noncomputable section

namespace StarDegree

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → Ω → ℝ}

/-- The two-star profile oscillates by at least the difference of squared degrees. See `thm:square`. -/
theorem quadratic (h : KernelOK μ W) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W 2 x ∈ Icc l u) :
    essSup (degree μ W) μ ^ 2 - essInf (degree μ W) μ ^ 2 ≤ u - l := by
  obtain ⟨hu, hl⟩ := endpoints h 2 hf
  norm_num at hu hl
  linarith

/-- The three-star profile controls the cube of the degree oscillation. See `thm:cube`. -/
theorem cubic (h : KernelOK μ W) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W 3 x ∈ Icc l u) :
    (essSup (degree μ W) μ - essInf (degree μ W) μ) ^ 3 ≤ u - l := by
  obtain ⟨hu, hl⟩ := endpoints h 3 hf
  norm_num at hu hl
  linarith

omit [IsProbabilityMeasure μ] in
/-- Constant degree makes every star profile constant. See `lem:flat`. -/
theorem constantProfile (_h : KernelOK μ W) (p : ℕ)
    (hd : Flat μ (degree μ W)) : Flat μ (profile μ W p) := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨c ^ p + p * (c * c ^ (p-1)), ?_⟩
  filter_upwards [hc] with x hx
  have eq : ∀ᵐ y ∂μ, W x y * degree μ W y ^ (p-1) = W x y * c ^ (p-1) :=
    hc.mono fun y hy => by rw [hy]
  unfold profile
  rw [integral_congr_ae eq, integral_mul_const]
  change degree μ W x ^ p + p * (degree μ W x * c ^ (p-1)) = _
  rw [hx]

/-- Constant two-star profile is equivalent to constant degree. See `thm:two`. -/
theorem twoStar (h : KernelOK μ W) :
    Flat μ (profile μ W 2) ↔ Flat μ (degree μ W) := by
  refine ⟨?_, constantProfile h 2⟩
  rintro ⟨c, hc⟩
  have diff := quadratic h (l := c) (u := c) (hc.mono fun x hx => ⟨hx.ge, hx.le⟩)
  obtain ⟨ha, hd, _⟩ := brackets h
  refine ⟨essInf (degree μ W) μ, ?_⟩
  filter_upwards [hd] with x hx
  exact le_antisymm (hx.2.trans (by nlinarith [hx.1, hx.2])) hx.1

/-- Constant three-star profile is equivalent to constant degree. See `thm:three`. -/
theorem threeStar (h : KernelOK μ W) :
    Flat μ (profile μ W 3) ↔ Flat μ (degree μ W) := by
  refine ⟨?_, constantProfile h 3⟩
  rintro ⟨c, hc⟩
  have diff := cubic h (l := c) (u := c) (hc.mono fun x hx => ⟨hx.ge, hx.le⟩)
  have rev : essSup (degree μ W) μ ≤ essInf (degree μ W) μ := by
    by_contra! hlt
    linarith [pow_pos (sub_pos.mpr hlt) 3]
  refine ⟨essInf (degree μ W) μ, ?_⟩
  filter_upwards [(brackets h).2.1] with x hx
  exact le_antisymm (hx.2.trans rev) hx.1

/-- Nonconstant degree at a constant star profile is bounded away from zero. See `lem:positive`. -/
theorem positiveMinimum (h : KernelOK μ W) (p : ℕ) (hp : 2 ≤ p)
    (hf : Flat μ (profile μ W p)) (hn : ¬Flat μ (degree μ W)) :
    0 < essInf (degree μ W) μ := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨ha, hd, _⟩ := brackets h
  by_contra! he
  have eq := le_antisymm he ha
  obtain ⟨up, lo⟩ := endpoints h p (l := c) (u := c)
    (hc.mono fun x hx => ⟨hx.ge, hx.le⟩)
  have np : p ≠ 0 := by omega
  have nk : p-1 ≠ 0 := by omega
  simp only [eq, zero_pow np, zero_pow nk, mul_zero, zero_mul, add_zero] at up lo
  apply hn
  refine ⟨0, ?_⟩
  filter_upwards [hd] with x hx
  have h0 := ha.trans hx.1
  by_contra! hne
  have pos := lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hne)) hx.2
  linarith [pow_pos pos p]

end StarDegree
