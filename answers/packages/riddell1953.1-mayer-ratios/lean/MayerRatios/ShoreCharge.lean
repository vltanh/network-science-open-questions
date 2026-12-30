module

public import MayerRatios.ShoreTrace

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A D : Set (Space d)}
    {w : Scene d → Space d → ℝ} {z t : ℝ}

def bill (f : Space d → ℝ) (A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) (x : Space d) :=
  localWeight A w Y x * insertRatio f A w z t Y x

def reward (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) :=
  futureZ f D (avail f) z t Y * Real.log (futureZ f A w z t Y)

def dropRate (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) :=
  -(changeZ f D (avail f) z t Y * Real.log (futureZ f A w z t Y) +
    futureZ f D (avail f) z t Y * (changeZ f A w z t Y / futureZ f A w z t Y))

/-- Local contribution before integration in time or configuration. -/
def charge (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (Y : Scene d) (x : Space d) :=
  futureZ f D (avail f) z t Y *
    (w Y x * insertRatio f A w z t Y x -
      avail f Y x * insertRatio f D (avail f) z t Y x * Real.log (insertRatio f A w z t Y x))

lemma Trace.bill_eq (hw : Trace f D A w) (hf : Repulsive f) (ha : Region A) (ht : t ≤ z)
    (Y : Scene d) :
    Integrable (bill f A w z t Y) ∧
    (∫ x, bill f A w z t Y x) = changeZ f A w z t Y / futureZ f A w z t Y := by
  have hi := Fields.response_int hf (hw.field hf ha ht Y) (hw.localField hf ha Y)
  unfold bill insertRatio
  simp only [← mul_div_assoc]
  exact ⟨hi.div_const _, integral_div _ _⟩

lemma Trace.charge_meas {X : Type} [MeasurableSpace X] (hw : Trace f D A w) (hf : Repulsive f)
    (hd : Region D) (ha : Region A) {Y : X → Scene d} (hy : Measurable Y)
    {x : X → Space d} (hx : Measurable x) {u : X → ℝ} (hu : Measurable u) (z : ℝ) :
    Measurable (fun a => charge f D A w z (u a) (Y a) (x a)) := by
  have hh := traceFull hf D
  have hm := hw.ratio_meas hf ha hy hu hx z
  exact (hh.future_meas hf hd hy hu z).mul
    (((hw.meas.comp (hy.prodMk hx)).mul hm).sub
      (((avail_meas hf hy hx).mul (hh.ratio_meas hf hd hy hu hx z)).mul hm.log))

lemma Trace.charge_bound (hw : Trace f D A w) (hf : Repulsive f)
    (hd : Region D) (ha : Region A) (ht : t ∈ Set.Icc 0 z) (Y : Scene d) (x : Space d) :
    |charge f D A w z t Y x| ≤ Real.exp (z*volume.real D) * (1+z*mass f) := by
  have hh := traceFull hf D
  obtain ⟨hp,hq⟩ := hw.unit hf Y x
  obtain ⟨ha₁,ha₂⟩ := availLimits hf Y x
  have hu := hw.ratio_pos hf ha ht.2 Y x
  have hv := hh.ratio_pos hf hd ht.2 Y x
  have hw' := (hw.ratio hf ha ht.2 Y x).2
  have hh' := (hh.ratio hf hd ht.2 Y x).2
  rw [charge,abs_mul,abs_of_pos (hh.pos hf hd ht.2 Y)]
  refine mul_le_mul ((hh.limits hf hd ht Y).2) ((abs_sub _ _).trans ?_)
    (abs_nonneg _) (Real.exp_pos _).le
  rw [abs_of_nonneg (mul_nonneg hp hu.le),abs_mul,abs_of_nonneg (mul_nonneg ha₁ hv.le)]
  exact add_le_add ((mul_le_of_le_one_left hu.le hq).trans hw')
    ((mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left hv.le ha₂).trans hh')).trans
      (hw.logBound hf ha ht Y x))

lemma Trace.drop_deriv (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (ht : t < z) (Y : Scene d) :
    HasDerivAt (fun s => reward f D A w z s Y) (dropRate f D A w z t Y) t := by
  have ha' := (hw.deriv hf ha ht Y).log (hw.pos hf ha ht.le Y).ne'
  have hd' := (traceFull hf D).deriv hf hd ht Y
  simpa only [neg_div, mul_neg, neg_mul, ← neg_add] using! hd'.mul ha'

lemma Trace.jump (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hs : A ⊆ D) (ht : t ≤ z) (Y : Scene d) (x : Space d) :
    mask D x * avail f Y x * reward f D A w z t (addPoint x Y) =
      futureZ f D (avail f) z t Y *
        (bill f D (avail f) z t Y x * Real.log (futureZ f A w z t Y) + bill f A w z t Y x) -
      mask A x * charge f D A w z t Y x := by
  by_cases hx : x ∈ D
  · rw [reward,(traceFull hf D).update hf hd ht Y hx,hw.update hf ha ht Y hx,ite_eq_left hx]
    by_cases hy : x ∈ A
    · rw [ite_eq_left hy, Real.log_mul (hw.pos hf ha ht Y).ne' (hw.ratio_pos hf ha ht Y x).ne']
      simp only [charge,bill,localWeight,mask_in hx,mask_in hy]
      ring
    rw [ite_eq_right hy,mul_one]
    simp only [bill,localWeight,mask_in hx,mask_out hy]
    ring
  have hy : x ∉ A := fun h => hx (hs h)
  simp [bill,localWeight,hx,hy]

lemma Trace.net (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hs : A ⊆ D) (ht : t ∈ Set.Icc 0 z) (Y : Scene d) :
    dropRate f D A w z t Y +
      (∫ x, mask D x * avail f Y x * reward f D A w z t (addPoint x Y)) =
    -(∫ x in A, charge f D A w z t Y x) := by
  have hh := traceFull hf D
  obtain ⟨hi,he⟩ := hw.bill_eq hf ha ht.2 Y
  obtain ⟨hj,hk⟩ := hh.bill_eq hf hd ht.2 Y
  have hm : Measurable (charge f D A w z t Y) :=
    hw.charge_meas hf hd ha measurable_const measurable_id measurable_const z
  have hc : Integrable (fun x => mask A x * charge f D A w z t Y x) :=
    ha.unit.int.mul_bdd hm.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hw.charge_bound hf hd ha ht Y x)
  have hg := ((hj.mul_const (Real.log (futureZ f A w z t Y))).add hi).const_mul
    (futureZ f D (avail f) z t Y)
  simp only [Pi.add_apply] at hg
  simp only [hw.jump hf hd ha hs ht.2]
  rw [integral_sub hg hc, integral_const_mul, integral_add (hj.mul_const _) hi,
    integral_mul_const, he, hk, maskIntegral ha.meas,dropRate]
  have hp := (hh.pos hf hd ht.2 Y).ne'
  field_simp
  ring

lemma Trace.majorant (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) : ∃ M > 0, ∀ t ∈ Set.Icc 0 z, ∀ Y,
      |reward f D A w z t Y| ≤ M ∧ |dropRate f D A w z t Y| ≤ M := by
  let e := Real.exp (z*volume.real D)
  let b := e * (z*volume.real A)
  let c := volume.real D * e * (z*volume.real A) + e * (volume.real A*Real.exp (z*volume.real A))
  refine ⟨1 + (b+c),by unfold c b e; positivity,?_⟩
  intro t ht Y
  have hh := traceFull hf D
  obtain ⟨_,hp⟩ := hh.limits hf hd ht Y
  obtain ⟨hq,hq'⟩ := hw.limits hf ha ht Y
  have hp' := (hh.pos hf hd ht.2 Y).le
  obtain ⟨hu,hu'⟩ := hh.change hf hd ht Y
  obtain ⟨hv,hv'⟩ := hw.change hf ha ht Y
  have hl := Real.log_nonneg hq
  have hl' := (Real.log_le_log (hw.pos hf ha ht.2 Y) hq').trans_eq (Real.log_exp _)
  have hv₁ := div_nonneg hv (hw.pos hf ha ht.2 Y).le
  have hv₂ := (div_le_self hv hq).trans hv'
  have hb : 0 ≤ b := by unfold b e; positivity
  have hc : 0 ≤ c := by unfold c e; positivity
  unfold reward dropRate
  rw [abs_of_nonneg (mul_nonneg hp' hl),abs_neg,
    abs_of_nonneg (add_nonneg (mul_nonneg hu hl) (mul_nonneg hp' hv₁))]
  refine ⟨(mul_le_mul hp hl' hl (Real.exp_pos _).le).trans ?_,
    (add_le_add (mul_le_mul hu' hl' hl (by positivity))
      (mul_le_mul hp hv₂ hv₁ (Real.exp_pos _).le)).trans ?_⟩
  · change b ≤ _
    linarith only [hc]
  change c ≤ _
  linarith only [hb]

lemma Trace.integral_path (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hs : A ⊆ D) (hz : 0 < z) :
    let p := fun t => ∫ Y, reward f D A w z t Y ∂ensemble f (mask D) t
    ContinuousOn p (Set.Icc 0 z) ∧ ∀ t ∈ Set.Ioo 0 z,
      HasDerivAt p (-(∫ Y, (∫ x in A, charge f D A w z t Y x) ∂ensemble f (mask D) t)) t := by
  have hh := traceFull hf D
  obtain ⟨M,hm,hb⟩ := hw.majorant hf hd ha hz.le
  have hm₁ (t : ℝ) := hh.future_meas hf hd measurable_id (measurable_const (a:=t)) z
  have hm₂ (t : ℝ) := hw.future_meas hf ha measurable_id (measurable_const (a:=t)) z
  have hp := ensemblePath hf hd.unit hz (U := reward f D A w z) (V := dropRate f D A w z)
    (fun t _ => (hm₁ t).mul (hm₂ t).log)
    (fun t _ => (((hh.change_meas hf hd measurable_id measurable_const z).mul
      (hm₂ t).log).add ((hm₁ t).mul
        ((hw.change_meas hf ha measurable_id measurable_const z).div (hm₂ t)))).neg)
    (fun Y => (hh.cont hf hd Y).mul ((hw.cont hf ha Y).log
      (fun t ht => (hw.pos hf ha ht.2 Y).ne')))
    (fun _ ht => hw.drop_deriv hf hd ha ht.2) hm (fun _ ht Y => (hb _ ht Y).1)
    (fun _ ht Y => (hb _ (Set.Ioo_subset_Icc_self ht) Y).2)
  refine ⟨hp.1,fun t ht => ?_⟩
  simpa only [hw.net hf hd ha hs (Set.Ioo_subset_Icc_self ht), integral_neg] using! hp.2 t ht

end
end MayerRatios.Shore
