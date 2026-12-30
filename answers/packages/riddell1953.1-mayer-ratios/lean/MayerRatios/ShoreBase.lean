module

public import MayerRatios.ShoreField

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f v g : Space d → ℝ} {A : Set (Space d)}

/-- Unit activity restricted to a region. -/
def mask (A : Set (Space d)) : Space d → ℝ := A.indicator 1

@[simp] lemma mask_in {x : Space d} (hx : x ∈ A) : mask A x = 1 :=
  Set.indicator_of_mem hx _

@[simp] lemma mask_out {x : Space d} (hx : x ∉ A) : mask A x = 0 :=
  Set.indicator_of_notMem hx _

lemma measMask (ha : MeasurableSet A) : Measurable (mask A) :=
  measurable_const.indicator ha

lemma maskLimits (A : Set (Space d)) (x : Space d) : 0 ≤ mask A x ∧ mask A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

lemma maskField (ha : MeasurableSet A) (hv : volume A ≠ ⊤) : Field (mask A) :=
  ⟨measMask ha, fun x => (maskLimits A x).1,
    (integrable_indicator_iff ha).mpr (integrableOn_const hv)⟩

lemma Field.mult (hv : Field v) (hg : Measurable g) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Field (fun x => v x * g x) := by
  have hn (x) := mul_nonneg (hv.nonneg x) (hb x).1
  refine ⟨hv.meas.mul hg, hn, hv.int.mono_nonneg (hv.meas.mul hg).aestronglyMeasurable
    (Eventually.of_forall hn) (Eventually.of_forall ?_)⟩
  exact fun x => mul_le_of_le_one_right (hv.nonneg x) (hb x).2

lemma Field.times (hv : Field v) {t : ℝ} (ht : 0 ≤ t) : Field (fun x => t * v x) :=
  ⟨measurable_const.mul hv.meas, fun x => mul_nonneg ht (hv.nonneg x), hv.int.const_mul _⟩

lemma Field.plus (hv : Field v) (hg : Field g) : Field (fun x => v x + g x) :=
  ⟨hv.meas.add hg.meas, fun x => add_nonneg (hv.nonneg x) (hg.nonneg x), hv.int.add hg.int⟩

lemma emptyField : Field (fun _ : Space d => (0:ℝ)) :=
  ⟨measurable_const, fun _ => le_rfl, integrable_zero _ _ _⟩

lemma maskIntegral (ha : MeasurableSet A) (g : Space d → ℝ) :
    (∫ x, mask A x * g x) = ∫ x in A, g x := by
  rw [← integral_indicator ha]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

lemma partMask (f : Space d → ℝ) (A : Set (Space d)) (t : ℝ) :
    part f (fun x => Real.exp t * mask A x) = realPartition f A t := by
  refine tsum_congr fun n => ?_
  unfold weighted gasCoeff
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc,
    integral_const_mul]
  rw [mul_div_assoc, mul_comm]
  rfl

lemma partZero (hf : Repulsive f) : part f (fun _ => 0) = 1 := by
  obtain ⟨h,h'⟩ := partRange hf emptyField
  exact le_antisymm (by simpa using h') h

lemma scene_meas {X : Type} [MeasurableSpace X] {g : Scene d → X}
    (h : ∀ n, Measurable (fun Y : Fin n → Space d => g ⟨n,Y⟩)) : Measurable g := by
  apply Measurable.of_comap_le
  exact le_iInf fun n => MeasurableSpace.comap_le_iff_le_map.mp
    (by rw [MeasurableSpace.comap_comp]; exact (h n).comap_le)

/-- Position of a particle, extended by zero beyond the configuration. -/
def place (j : ℕ) (Y : Scene d) : Space d := if hj : j < Y.1 then Y.2 ⟨j,hj⟩ else 0

lemma place_meas (j : ℕ) : Measurable (place (d:=d) j) := by
  apply scene_meas
  intro n
  by_cases hj : j < n
  · simpa [place, hj] using measurable_pi_apply (X := fun _ : Fin n => Space d) ⟨j,hj⟩
  · simp [place,hj]

lemma mult_meas {X : Type} [MeasurableSpace X] {Y : X → Scene d}
    (hy : Measurable Y) {b : X → Space d → ℝ} (hb : Measurable (Function.uncurry b)) :
    Measurable (fun x => ∏ j, b x ((Y x).2 j)) := by
  have hm : Measurable (fun a : ℕ × X => ∏ j ∈ range a.1, b a.2 (place j (Y a.2))) :=
    measurable_from_prod_countable_right fun n => Finset.measurable_prod (range n) fun j _ =>
      hb.comp (measurable_id.prodMk ((place_meas j).comp hy))
  have hl : Measurable (fun s : Scene d => s.1) := scene_meas fun _ => measurable_const
  convert hm.comp ((hl.comp hy).prodMk measurable_id) using 1
  funext x
  change _ = ∏ j ∈ range (Y x).1, b x (place j (Y x))
  rw [← Fin.prod_univ_eq_prod_range]
  simp [place]

lemma avail_meas {X : Type} [MeasurableSpace X] (hf : Repulsive f)
    {Y : X → Scene d} (hy : Measurable Y) {v : X → Space d} (hv : Measurable v) :
    Measurable (fun a => avail f (Y a) (v a)) :=
  mult_meas hy (b := fun a y => 1 - f (v a-y))
    (measurable_const.sub (hf.meas.comp ((hv.comp measurable_fst).sub measurable_snd)))

lemma availLimits (hf : Repulsive f) (Y : Scene d) (x : Space d) :
    0 ≤ avail f Y x ∧ avail f Y x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => sub_nonneg.mpr (hf.le_one _),
    prod_le_one₀ (fun _ _ => sub_nonneg.mpr (hf.le_one _))
      fun _ _ => sub_le_self _ (hf.nonneg _)⟩

lemma availAdd (hf : Repulsive f) (Y : Scene d) (x y : Space d) :
    avail f (addPoint x Y) y = avail f Y y * (1 - f (x-y)) := by
  change (∏ i : Fin (Y.1+1), (1 - f (y - Fin.cons (α := fun _ => Space d) x Y.2 i))) = _
  rw [Fin.prod_univ_succ]
  simp [avail, ← hf.even (x-y), neg_sub, mul_comm]

lemma part_le_of_le (hf : Repulsive f) (hv : Field v) (hg : Field g)
    (hle : v ≤ g) : part f v ≤ Real.exp (∫ x, g x) :=
  (partRange hf hv).2.trans (Real.exp_le_exp.mpr (integral_mono hv.int hg.int hle))

lemma response_meas {X : Type} [MeasurableSpace X] (hf : Repulsive f)
    {v h : X → Space d → ℝ} (hv : Measurable (Function.uncurry v))
    (hh : Measurable (Function.uncurry h)) : Measurable (fun a => response f (v a) (h a)) := by
  have hm : Measurable (fun p : X × Space d => part f (blocked f (v p.1) p.2)) :=
    measurablePart hf (v := fun p : X × Space d => blocked f (v p.1) p.2)
      ((hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_const.sub (hf.meas.comp ((measurable_snd.comp measurable_fst).sub
          measurable_snd))))
  exact (hh.mul hm).stronglyMeasurable.integral_prod_right'.measurable

lemma responseBound (hf : Repulsive f) (hv : Field v) (hg : Field g) :
    0 ≤ response f v g ∧ response f v g ≤ (∫ x, g x) * Real.exp (∫ x, v x) := by
  have hm := measurablePart hf (Fields.blocked_family hf hv.meas)
  have hp (x) := mul_nonneg (hg.nonneg x) (Fields.part_pos hf (Fields.blocked_field hf hv x)).le
  have hl (x) := mul_le_mul_of_nonneg_left
    (part_le_of_le hf (Fields.blocked_field hf hv x) hv (Fields.blocked_le hf hv x)) (hg.nonneg x)
  refine ⟨integral_nonneg hp, ?_⟩
  rw [← integral_mul_const]
  have hi := hg.int.mul_const (Real.exp (∫ x, v x))
  exact integral_mono (hi.mono_nonneg (hg.meas.mul hm).aestronglyMeasurable
    (.of_forall hp) (.of_forall hl)) hi hl

lemma meas_int_finite {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    Integrable g μ :=
  (integrable_const M).mono' hg.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

end
end MayerRatios.Shore
