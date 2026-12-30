module

public import MayerRatios.ShoreCharge

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A D : Set (Space d)}
    {w : Scene d → Space d → ℝ} {z t : ℝ}

def clock (z u : ℝ) := min z (max u 0)

lemma clock_mem (hz : 0 ≤ z) (t : ℝ) : clock z t ∈ Set.Icc 0 z :=
  ⟨le_min hz (le_max_right _ _),min_le_left _ _⟩

lemma clock_at (ht : t ∈ Set.Icc 0 z) : clock z t = t :=
  (congrArg (min z) (max_eq_left ht.1)).trans (min_eq_right ht.2)

lemma clock_meas (z : ℝ) : Measurable (clock z) :=
  measurable_const.min (measurable_id.max measurable_const)

/-- Expectation of the unnormalized contribution at a given time and point. -/
def flow (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z t : ℝ) (x : Space d) :=
  ∫ Y, charge f D A w z (clock z t) Y x ∂ensemble f (mask D) (clock z t)

def allocated (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (z : ℝ) (x : Space d) :=
  (∫ t in Set.Ioc 0 z, flow f D A w z t x) / Z f D z

lemma flow_eq (f : Space d → ℝ) (D A : Set (Space d)) (w : Scene d → Space d → ℝ)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    flow f D A w z t x =
      ∫ Y, charge f D A w z t Y x ∂ensemble f (mask D) t := by
  rw [flow,clock_at ht]

lemma Trace.charge_int (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    Integrable (fun Y => charge f D A w z t Y x) (ensemble f (mask D) t) := by
  have := ensembleFinite hf hd.unit ht.1
  exact meas_int_finite (hw.charge_meas hf hd ha measurable_id measurable_const measurable_const z)
    (fun Y => hw.charge_bound hf hd ha ht Y x)

lemma Trace.flow_meas (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) :
    Measurable (Function.uncurry (flow f D A w z)) := by
  let g := fun p : ℝ × Space d => clock z p.1
  have hg : Measurable g := (clock_meas z).comp measurable_fst
  exact ensembleMeasurable hf hd.unit hg (fun p => (clock_mem hz p.1).1)
    (U:=fun p Y => charge f D A w z (g p) Y p.2)
    (hw.charge_meas hf hd ha measurable_snd (measurable_snd.comp measurable_fst)
      (hg.comp measurable_fst) z)
    (fun p => hw.charge_int hf hd ha (clock_mem hz p.1) p.2)

lemma no_mark (hf : Repulsive f) (hd : Region D) (ht : t ∈ Set.Icc 0 z) :
    (∫ Y, futureZ f D (avail f) z t Y ∂ensemble f (mask D) t) = Z f D z := by
  have h := combine hf (hd.flat (sub_nonneg.mpr ht.2)) hd.unit ht.1
  have hl (Y : Scene d) : damp f Y (flat D (z-t)) = rest D (avail f) z t Y := by
    funext y
    simp [flat,damp,rest,localWeight,mul_assoc]
  have hr : (fun x => flat D (z-t) x + t*mask D x) = flat D z := by
    funext x
    unfold flat
    ring
  simp only [hl,hr] at h
  exact h

lemma future_int (hf : Repulsive f) (hd : Region D) (ht : t ∈ Set.Icc 0 z) :
    Integrable (futureZ f D (avail f) z t) (ensemble f (mask D) t) := by
  have := ensembleFinite hf hd.unit ht.1
  have hh := traceFull hf D
  exact meas_int_finite (hh.future_meas hf hd measurable_id measurable_const z)
    (M:=Real.exp (z*volume.real D)) (fun Y => by
      rw [abs_of_pos (hh.pos hf hd ht.2 Y)]
      exact (hh.limits hf hd ht Y).2)

lemma flow_volume_bound (hf : Repulsive f) (hd : Region D) (ht : t ∈ Set.Icc 0 z) :
    (ensemble f (mask D) t).real Set.univ ≤ Z f D z := by
  have := ensembleFinite hf hd.unit ht.1
  have hh := traceFull hf D
  rw [← no_mark hf hd ht,← integral_indicator_one MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_def]
  have hi := future_int hf hd ht
  exact integral_mono (integrable_const _) hi fun Y => (hh.limits hf hd ht Y).1

lemma Trace.flow_bound (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) (t : ℝ) (x : Space d) :
    |flow f D A w z t x| ≤ Real.exp (z*volume.real D)*(1+z*mass f)*Z f D z := by
  have ht := clock_mem hz t
  have := ensembleFinite hf hd.unit ht.1
  have hn : 0 < mass f := hf.pos
  rw [flow, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=Real.exp (z*volume.real D)*(1+z*mass f))
    (.of_forall fun Y => ?_)).trans (mul_le_mul_of_nonneg_left
      (flow_volume_bound hf hd ht) (by positivity))
  rw [Real.norm_eq_abs]
  exact hw.charge_bound hf hd ha ht Y x

lemma Trace.flow_int (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) (x : Space d) :
    IntegrableOn (fun t => flow f D A w z t x) (Set.Ioc 0 z) := by
  have hm := (hw.flow_meas hf hd ha hz).comp ((measurable_id (α:=ℝ)).prodMk
    (measurable_const (a:=x)))
  simp only [Function.comp_def,Function.uncurry,id_eq] at hm
  exact meas_int_finite (μ:=volume.restrict (Set.Ioc 0 z)) hm
    (fun t => hw.flow_bound hf hd ha hz t x)

lemma Trace.flow_joint (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) {E : Set (Space d)} (he : Region E) :
    Integrable (Function.uncurry (flow f D A w z))
      ((volume.restrict (Set.Ioc 0 z)).prod (volume.restrict E)) := by
  have := he.restrict
  exact meas_int_finite (hw.flow_meas hf hd ha hz)
    (fun p => hw.flow_bound hf hd ha hz p.1 p.2)

lemma Trace.allocated_int (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) {E : Set (Space d)} (he : Region E) :
    IntegrableOn (allocated f D A w z) E :=
  (hw.flow_joint hf hd ha hz he).integral_prod_right.div_const _

lemma Trace.allocated_meas (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D)
    (ha : Region A) (hz : 0 ≤ z) : Measurable (allocated f D A w z) :=
  ((hw.flow_meas hf hd ha hz).stronglyMeasurable.integral_prod_left'
    (μ:=volume.restrict (Set.Ioc 0 z))).measurable.div measurable_const

lemma Trace.swap (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (ht : t ∈ Set.Icc 0 z) :
    (∫ Y, (∫ x in A, charge f D A w z t Y x) ∂ensemble f (mask D) t) =
      ∫ x in A, flow f D A w z t x := by
  simp only [flow_eq f D A w ht]
  have := ha.restrict
  have := ensembleFinite hf hd.unit ht.1
  exact integral_integral_swap (meas_int_finite
    (hw.charge_meas hf hd ha measurable_fst measurable_snd measurable_const z)
      fun p => hw.charge_bound hf hd ha ht p.1 p.2)

/-- Revealing the marked particles accounts for the entire logarithm. -/
theorem Trace.account (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D)
    (ha : Region A) (hs : A ⊆ D) (hz : 0 < z) :
    (∫ x in A, allocated f D A w z x) = Real.log (Z f A z) := by
  let p := fun u => ∫ Y, reward f D A w z u Y ∂ensemble f (mask D) u
  let g := fun u => -(∫ x in A, flow f D A w z u x)
  have hi : IntervalIntegrable g volume 0 z :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
      (hw.flow_joint hf hd ha hz.le ha).integral_prod_left.neg
  have hp := hw.integral_path hf hd ha hs hz
  have he (t : ℝ) (ht : t ∈ Set.Ioo 0 z) : HasDerivAt p (g t) t := by
    have h := hp.2 t ht
    rw [hw.swap hf hd ha (Set.Ioo_subset_Icc_self ht)] at h
    exact h
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le hp.1 he hi
  have ha₀ : p 0 = Z f D z * Real.log (Z f A z) := by
    rw [show p 0 = _ from ensembleEmpty hf hd.unit (reward f D A w z 0)]
    rw [reward,hw.start,(traceFull hf D).start]
  have ha₁ : p z = 0 := by
    simp [p,reward,Trace.finish hf]
  change (∫ t in (0:ℝ)..z, g t) = p z - p 0 at hc
  unfold g at hc
  rw [intervalIntegral.integral_of_le hz.le,integral_neg,ha₀,ha₁,zero_sub,neg_inj] at hc
  unfold allocated
  rw [integral_div,← integral_integral_swap (hw.flow_joint hf hd ha hz.le ha),
    hc,mul_div_cancel_left₀ _ (Z_pos hf hd hz.le).ne']

lemma entropy {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v*(Real.log u-Real.log v) ≤ u-v := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hv)) hv.le
  rwa [Real.log_div hu.ne' hv.ne',mul_sub v (u/v),mul_div_cancel₀ _ hv.ne',mul_one] at h

lemma charge_range (hf : Repulsive f) (hd : Region D) (ht : t ≤ z)
    (Y : Scene d) (x : Space d) :
    0 ≤ charge f D D (avail f) z t Y x ∧
      charge f D D (avail f) z t Y x ≤ futureZ f D (avail f) z t Y := by
  have hh := traceFull hf D
  let r := insertRatio f D (avail f) z t Y x
  have hr : 0 < r := hh.ratio_pos hf hd ht Y x
  have hl := Real.log_nonpos hr.le (hh.ratio hf hd ht Y x).2
  obtain ⟨hp,hq⟩ := availLimits hf Y x
  have he := entropy zero_lt_one hr
  rw [Real.log_one] at he
  have h := (hh.pos hf hd ht Y).le
  have hv : 0 ≤ r-r*Real.log r :=
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hr.le hl).trans hr.le)
  have hu : r-r*Real.log r ≤ 1 := by linarith
  unfold charge
  rw [mul_assoc (avail f Y x),← mul_sub]
  exact ⟨mul_nonneg h (mul_nonneg hp hv),mul_le_of_le_one_right h
    ((mul_le_of_le_one_left hv hq).trans hu)⟩

lemma flow_range (hf : Repulsive f) (hd : Region D) (ht : t ∈ Set.Icc 0 z)
    (x : Space d) :
    0 ≤ flow f D D (avail f) z t x ∧ flow f D D (avail f) z t x ≤ Z f D z := by
  have := ensembleFinite hf hd.unit ht.1
  have hh := traceFull hf D
  rw [flow_eq f D D (avail f) ht, ← no_mark hf hd ht]
  have hi := future_int hf hd ht
  exact ⟨integral_nonneg fun Y => (charge_range hf hd ht.2 Y x).1,
    integral_mono (hh.charge_int hf hd hd ht x) hi fun Y => (charge_range hf hd ht.2 Y x).2⟩

lemma allocated_range (hf : Repulsive f) (hd : Region D) (hz : 0 ≤ z)
    (x : Space d) :
    0 ≤ allocated f D D (avail f) z x ∧ allocated f D D (avail f) z x ≤ z := by
  have hp := Z_pos hf hd hz
  have h := (traceFull hf D).flow_int hf hd hd hz x
  unfold allocated
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht =>
    (flow_range hf hd (Set.Ioc_subset_Icc_self ht) x).1) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  refine (setIntegral_mono_on h (integrable_const (Z f D z)) measurableSet_Ioc
    fun _ ht => (flow_range hf hd (Set.Ioc_subset_Icc_self ht) x).2).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left hz]

end
end MayerRatios.Shore
