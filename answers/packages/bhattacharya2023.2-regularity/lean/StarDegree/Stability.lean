module

public import StarDegree.Examples

@[expose] public section
open MeasureTheory Filter Set Function Topology
open scoped Classical
noncomputable section

namespace StarDegree

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → Ω → ℝ}

/-- A bounded nonnegative input gives integrable weighted rows. See `lem:average`. -/
theorem averaging (h : KernelOK μ W) {g : Ω → ℝ} (hg : UnitRange μ g) :
    Integrable (fun z : Ω × Ω => W z.1 z.2 * g z.2) (μ.prod μ) ∧
    Integrable (action μ W g) μ := by
  have hi : Integrable (fun z : Ω × Ω => W z.1 z.2 * g z.2) (μ.prod μ) := by
    apply Integrable.of_bound (h.1.mul hg.1.comp_snd) 1
    have he : ∀ᵐ z ∂μ.prod μ, g z.2 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae hg.2
    filter_upwards [h.2, he] with z hz hw
    change ‖W z.1 z.2 * g z.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1 hw.1)]
    exact (mul_le_of_le_one_right hz.1 hw.2).trans hz.2
  exact ⟨hi, hi.integral_prod_left⟩

/-- Symmetry identifies the integral of the kernel action. See `lem:balance`. -/
theorem balance (h : KernelOK μ W) (hs : SymmetricAE μ W) {g : Ω → ℝ}
    (hg : UnitRange μ g) :
    (∫ x, action μ W g x ∂μ) = ∫ x, degree μ W x * g x ∂μ := by
  have hi : Integrable (uncurry fun x y => W x y * g y) (μ.prod μ) :=
    (averaging h hg).1
  unfold action
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with y hy
  rw [degree, ← integral_mul_const]
  exact integral_congr_ae (hy.mono fun x hx => congrArg (· * g y) hx.symm)

private lemma degreesUnit (h : KernelOK μ W) : UnitRange μ (degree μ W) :=
  ⟨(rows h).1, (rows h).2.mono fun _ hx => hx.2⟩

private lemma liftedUnit (h : KernelOK μ W) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    UnitRange μ (fun x => max (degree μ W x) r) := by
  have hd := degreesUnit h
  refine ⟨hd.1.sup aestronglyMeasurable_const, ?_⟩
  filter_upwards [hd.2] with x hx
  exact ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hr.2⟩

/-- The clipped neighbor average dominates the original and constant averages. See `lem:lift`. -/
theorem lowerAction (h : KernelOK μ W) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, 0 ≤ action μ W (degree μ W) x ∧
      max (action μ W (degree μ W) x) (degree μ W x * r) ≤
        action μ W (fun y => max (degree μ W y) r) x := by
  have hd := degreesUnit h
  have hi := (averaging h hd).1.prod_right_ae
  have hj := (averaging h (liftedUnit h hr)).1.prod_right_ae
  filter_upwards [(rows h).2, Measure.ae_ae_of_ae_prod h.2, hi, hj] with x hx row i j
  unfold action
  refine ⟨?_, max_le ?_ ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [row, hd.2] with y hy dy
    exact mul_nonneg hy.1 dy.1
  · apply integral_mono_ae i j
    filter_upwards [row] with y hy
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hy.1
  · rw [degree, ← integral_mul_const]
    apply integral_mono_ae (hx.1.mul_const r) j
    filter_upwards [row] with y hy
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hy.1

/-- A scalar estimate compensates tradeoffs between the center and leaves. See `lem:scalar`. -/
theorem scalarBound {d r t u : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : max t (d*r) ≤ u) :
    (d-r)^2 + 2*(d*max d r) + 2*r^2 ≤ |d^2 + 2*t - 3*r^2| + 2*u + 2*d^2 := by
  obtain ⟨hut, hud⟩ := max_le_iff.mp hu
  rcases le_total d r with hl | hh
  · rw [max_eq_right hl]
    linarith [neg_le_abs (d^2 + 2*t - 3*r^2)]
  rw [max_eq_left hh]
  rcases le_total d (3*r) with hm | hm
  · linarith [abs_nonneg (d^2 + 2*t - 3*r^2),
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hm)]
  · nlinarith [le_abs_self (d^2 + 2*t - 3*r^2)]

private lemma boundedIntegrable {f : Ω → ℝ} (hf : UnitRange μ f) : Integrable f μ := by
  apply Integrable.of_bound hf.1 1
  filter_upwards [hf.2] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

omit [IsProbabilityMeasure μ] in
private lemma productUnit {f g : Ω → ℝ} (hf : UnitRange μ f) (hg : UnitRange μ g) :
    UnitRange μ (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h k
  exact ⟨mul_nonneg h.1 k.1, (mul_le_of_le_one_right h.1 k.2).trans h.2⟩

/-- The integral two-star discrepancy bounds the squared distance to constant degree. See `thm:stability`. -/
theorem stability (h : KernelOK μ W) (hs : SymmetricAE μ W)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr2 : (∫ x, degree μ W x ^ 2 ∂μ) = r^2) :
    (∫ x, (degree μ W x - r)^2 ∂μ) ≤ ∫ x, |profile μ W 2 x - 3*r^2| ∂μ := by
  let d := degree μ W
  let w := fun x => max (d x) r
  have hd : UnitRange μ d := degreesUnit h
  have hw : UnitRange μ w := liftedUnit h hr
  have ee (x : Ω) : profile μ W 2 x = d x ^ 2 + 2 * action μ W d x := by
    simp [profile, d, action]
  have iD : Integrable (fun x => d x ^ 2) μ := by
    simpa only [pow_two] using boundedIntegrable (productUnit hd hd)
  have iW : Integrable (fun x => d x * w x) μ := boundedIntegrable (productUnit hd hw)
  have iH : Integrable (fun x => (d x - r)^2) μ := by
    apply Integrable.of_bound ((hd.1.sub aestronglyMeasurable_const).pow 2) 1
    filter_upwards [hd.2] with x hx
    change ‖(d x - r)^2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ 1-(d x-r) by linarith [hx.2, hr.1])
        (show 0 ≤ 1+(d x-r) by linarith [hx.1, hr.2])]
  have it : Integrable (action μ W d) μ := (averaging h hd).2
  have iu : Integrable (action μ W w) μ := (averaging h hw).2
  have ie : Integrable (fun x => |profile μ W 2 x - 3*r^2|) μ := by
    simp_rw [ee]
    exact ((iD.add (it.const_mul 2)).sub (integrable_const _)).abs
  have lc := integrable_const (μ := μ) (2 * r^2)
  have lev : ∀ᵐ x ∂μ, (d x-r)^2 + 2*(d x*w x) + 2*r^2 ≤
      |profile μ W 2 x - 3*r^2| + 2*action μ W w x + 2*d x^2 := by
    filter_upwards [lowerAction h hr] with x hx
    rw [ee]
    exact scalarBound hr.1 hx.1 hx.2
  have cmp := integral_mono_ae ((iH.add (iW.const_mul 2)).add lc)
    ((ie.add (iu.const_mul 2)).add (iD.const_mul 2)) lev
  simp only [Pi.add_apply] at cmp
  have ihw : Integrable (fun x => (d x-r)^2 + 2*(d x*w x)) μ :=
    iH.add (iW.const_mul 2)
  have ieu : Integrable (fun x => |profile μ W 2 x - 3*r^2| + 2*action μ W w x) μ :=
    ie.add (iu.const_mul 2)
  rw [integral_add ihw lc, integral_add iH (iW.const_mul 2),
    integral_add ieu (iD.const_mul 2),
    integral_add ie (iu.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, balance h hs hw] at cmp
  have hconst : (∫ _ : Ω, r^2 ∂μ) = r^2 := by simp
  simp only [hconst, d, hr2] at cmp
  linarith

end StarDegree
