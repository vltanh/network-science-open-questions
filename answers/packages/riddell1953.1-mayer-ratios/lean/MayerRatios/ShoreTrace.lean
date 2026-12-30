module

public import MayerRatios.ShoreExposure

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A D : Set (Space d)}
    {w : Scene d → Space d → ℝ} {z t : ℝ}

lemma Trace.limits (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ∈ Set.Icc 0 z) (Y : Scene d) :
    1 ≤ futureZ f A w z t Y ∧ futureZ f A w z t Y ≤ Real.exp (z * volume.real A) := by
  have hh := hw.field hf ha ht.2 Y
  refine ⟨(partRange hf hh).1, (part_le_of_le hf hh (ha.flat (ht.1.trans ht.2))
    (hw.le ht Y)).trans_eq ?_⟩
  rw [show flat A z = fun x => z * mask A x from rfl, integral_const_mul,
    mask,integral_indicator_one ha.meas]

lemma Trace.pos (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ≤ z) (Y : Scene d) :
    0 < futureZ f A w z t Y := Fields.part_pos hf (hw.field hf ha ht Y)

lemma Trace.change (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ∈ Set.Icc 0 z) (Y : Scene d) :
    0 ≤ changeZ f A w z t Y ∧
      changeZ f A w z t Y ≤ volume.real A * Real.exp (z * volume.real A) := by
  have hv := hw.field hf ha ht.2 Y
  have hg := hw.localField hf ha Y
  have hi := integral_mono hg.int ha.unit.int (hw.local_le Y)
  have hj := integral_mono hv.int (ha.flat (ht.1.trans ht.2)).int (hw.le ht Y)
  rw [show flat A z = fun x => z * mask A x from rfl,integral_const_mul] at hj
  rw [mask, integral_indicator_one ha.meas] at hi hj
  obtain ⟨h,h'⟩ := responseBound hf hv hg
  exact ⟨h,h'.trans (mul_le_mul hi (Real.exp_le_exp.mpr hj) (Real.exp_pos _).le
    measureReal_nonneg)⟩

lemma Trace.ratio (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ≤ z) (Y : Scene d) (x : Space d) :
    Real.exp (-(z-t)*mass f) ≤ insertRatio f A w z t Y x ∧ insertRatio f A w z t Y x ≤ 1 := by
  have hv := hw.field hf ha ht Y
  have hp := hw.pos hf ha ht Y
  exact ⟨(le_div_iff₀ hp).mpr (Fields.blocked_lower hf hv (hw.max ht Y) x),
    (div_le_one hp).mpr
      (Fields.part_mono hf (Fields.blocked_field hf hv x) hv (Fields.blocked_le hf hv x))⟩

lemma Trace.ratio_pos (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ≤ z) (Y : Scene d) (x : Space d) :
    0 < insertRatio f A w z t Y x :=
  (Real.exp_pos _).trans_le (hw.ratio hf ha ht Y x).1

lemma Trace.logBound (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t ∈ Set.Icc 0 z) (Y : Scene d) (x : Space d) :
    |Real.log (insertRatio f A w z t Y x)| ≤ z*mass f := by
  obtain ⟨hp,hq⟩ := hw.ratio hf ha ht.2 Y x
  rw [abs_of_nonpos (Real.log_nonpos (hw.ratio_pos hf ha ht.2 Y x).le hq), neg_le, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_self _ ht.1))
    (show 0 ≤ mass f from hf.pos.le) |>.trans
      ((Real.le_log_iff_exp_le (hw.ratio_pos hf ha ht.2 Y x)).mpr hp)

lemma Trace.cont (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (Y : Scene d) : ContinuousOn (fun t => futureZ f A w z t Y) (Set.Icc 0 z) := by
  have hp := (partPath hf emptyField (hw.localField hf ha Y)).1.comp
    (continuousOn_const (c:=z) |>.sub continuousOn_id)
    (s:=Set.Icc 0 z) (fun _ ht => sub_nonneg.mpr ht.2)
  simpa only [Function.comp_def, zero_add] using! hp

lemma Trace.deriv (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (ht : t < z) (Y : Scene d) :
    HasDerivAt (fun s => futureZ f A w z s Y) (-changeZ f A w z t Y) t := by
  have hp := (partPath hf emptyField (hw.localField hf ha Y)).2 (z-t) (sub_pos.mpr ht)
  simpa only [Function.comp_def, zero_add, mul_neg, mul_one] using!
    hp.comp t ((hasDerivAt_id' t).const_sub z)

variable {X : Type} [MeasurableSpace X] {Y : X → Scene d} {u : X → ℝ}

lemma Trace.local_meas (hw : Trace f D A w) (ha : Region A) (hy : Measurable Y) :
    Measurable (Function.uncurry fun a => localWeight A w (Y a)) :=
  ((measMask ha.meas).comp measurable_snd).mul
    (hw.meas.comp ((hy.comp measurable_fst).prodMk measurable_snd))

lemma Trace.rest_meas (hw : Trace f D A w) (ha : Region A) (hy : Measurable Y)
    (hu : Measurable u) (z : ℝ) :
    Measurable (Function.uncurry fun a => rest A w z (u a) (Y a)) :=
  (measurable_const.sub (hu.comp measurable_fst)).mul (hw.local_meas ha hy)

lemma Trace.future_meas (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (hy : Measurable Y) (hu : Measurable u) (z : ℝ) :
    Measurable (fun a => futureZ f A w z (u a) (Y a)) :=
  measurablePart hf (hw.rest_meas ha hy hu z)

lemma Trace.change_meas (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (hy : Measurable Y) (hu : Measurable u) (z : ℝ) :
    Measurable (fun a => changeZ f A w z (u a) (Y a)) :=
  response_meas hf (hw.rest_meas ha hy hu z) (hw.local_meas ha hy)

lemma Trace.ratio_meas (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A)
    (hy : Measurable Y) (hu : Measurable u) {x : X → Space d} (hx : Measurable x) (z : ℝ) :
    Measurable (fun a => insertRatio f A w z (u a) (Y a) (x a)) :=
  (measurablePart hf (v := fun a => blocked f (rest A w z (u a) (Y a)) (x a))
    ((hw.rest_meas ha hy hu z).mul
      (measurable_const.sub (hf.meas.comp ((hx.comp measurable_fst).sub
        measurable_snd))))).div (hw.future_meas hf ha hy hu z)

lemma Trace.start (hw : Trace f D A w) (z : ℝ) :
    futureZ f A w z 0 ⟨0,Fin.elim0⟩ = Z f A z := by
  refine congrArg (part f) ?_
  funext x
  simp [rest,localWeight,hw.init,flat]

lemma Trace.finish (hf : Repulsive f) (A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z : ℝ) (Y : Scene d) : futureZ f A w z z Y = 1 := by
  unfold futureZ
  rw [show rest A w z z Y = fun _ => 0 by ext; simp [rest],partZero hf]

lemma Trace.update (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A) (ht : t ≤ z)
    (Y : Scene d) {x : Space d} (hx : x ∈ D) :
    futureZ f A w z t (addPoint x Y) =
      futureZ f A w z t Y * (if x ∈ A then insertRatio f A w z t Y x else 1) := by
  split_ifs with hx'
  · rw [insertRatio,mul_div_cancel₀ _ (hw.pos hf ha ht Y).ne']
    refine congrArg (part f) ?_
    ext y
    simp [blocked,rest,localWeight,hw.step Y x hx,hx',mul_assoc]
  rw [mul_one]
  refine congrArg (part f) ?_
  ext y
  simp [rest,localWeight,hw.step Y x hx,hx']

end
end MayerRatios.Shore
