module

public import Entrance.First
public import Mathlib.Probability.Independence.Integration

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v : ℝ}

theorem independent_pair {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hxy : IndepFun X Y μ) (hxyz : IndepFun (fun ω => (X ω, Y ω)) Z μ) :
    IndepFun X (fun ω => (Y ω, Z ω)) μ := by
  have hyz : IndepFun Y Z μ := hxyz.comp measurable_snd measurable_id
  have h₁ := hxyz.map_prod_eq_prod_map_map (hx.prodMk hy).aemeasurable hz.aemeasurable
  rw [hxy.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable] at h₁
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable (hy.prodMk hz).aemeasurable,
    hyz.map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable]
  have h₂ := congrArg (Measure.map (⇑(MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ _))) h₁
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hx.prodMk hy).prodMk hz),
    (measurePreserving_prodAssoc _ _ _).map_eq] at h₂
  exact h₂

omit [IsProbabilityMeasure μ] in
theorem independent_measure {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (h : IndepFun X Y μ) {S : Set α} {R : Set β}
    (hS : MeasurableSet S) (hR : MeasurableSet R) :
    μ.real (X ⁻¹' S ∩ Y ⁻¹' R) = μ.real (X ⁻¹' S) * μ.real (Y ⁻¹' R) := by
  simp only [measureReal_def, h.measure_inter_preimage_eq_mul S R hS hR, ENNReal.toReal_mul]

omit [IsProbabilityMeasure μ] in
theorem independent_integral {α : Type} [MeasurableSpace α] {X : Ω → ℝ} {Y : Ω → α}
    (hx : Measurable X) (hy : Measurable Y) (h : IndepFun X Y μ) {S : Set α}
    (hS : MeasurableSet S) :
    (∫ ω in Y ⁻¹' S, X ω ∂μ) = (∫ ω, X ω ∂μ) * μ.real (Y ⁻¹' S) := by
  let E := Y ⁻¹' S
  have he := hy hS
  have hind : IndepFun X (E.indicator (fun _ => (1:ℝ))) μ := by
    have h' : IndepFun X ((S.indicator (fun _ => (1:ℝ))) ∘ Y) μ :=
      h.comp measurable_id (measurable_const.indicator hS)
    convert h' using 1
    ext ω
    simp [E, Set.indicator, Function.comp]
  have step := hind.integral_mul_eq_mul_integral hx.aestronglyMeasurable
    (measurable_const.indicator he).aestronglyMeasurable
  have hm : (X * E.indicator (fun _ => (1:ℝ))) = E.indicator X := by
    ext ω
    by_cases hw : ω ∈ E <;> simp [Set.indicator, hw]
  rw [hm, integral_indicator he, integral_indicator he, setIntegral_const, smul_eq_mul, mul_one] at step
  exact step

omit [IsProbabilityMeasure μ] in
theorem brownian_integrable (h : DriverLaw μ B T c) (hu : 0 ≤ u) :
    Integrable (fun ω => B ω u) μ := h.brownian.integrable_eval ⟨u, hu⟩

omit [IsProbabilityMeasure μ] in
theorem brownian_mean (h : DriverLaw μ B T c) (hu : 0 ≤ u) :
    (∫ ω, B ω u ∂μ) = 0 := h.brownian.integral_eval ⟨u, hu⟩

omit [MeasurableSpace Ω] in
theorem past_measurable {α : Type} [MeasurableSpace α] {X : α → ℝ → ℝ}
    (h : Measurable X) (v : ℝ) : Measurable (past X v) :=
  Measurable.of_eval fun _ => h.eval

theorem independent_increment (h : DriverLaw μ B T c) (hv : 0 ≤ v) (hvu : v ≤ u) :
    IndepFun (fun ω => B ω u - B ω v) (fun ω => (past B v ω, T ω)) μ := by
  let v' : ℝ≥0 := ⟨v, hv⟩
  let d : ℝ≥0 := ⟨u-v, sub_nonneg.mpr hvu⟩
  let j (w : ℝ) : Set.Iic v' := ⟨⟨max 0 (min v w), le_max_left _ _⟩, max_le hv (min_le_left _ _)⟩
  have hshift := (h.brownian.indepFun_shift v').comp (measurable_pi_apply d)
    (Measurable.of_eval (f := fun (x : Set.Iic v' → ℝ) (w : ℝ) => x (j w))
      fun w => measurable_pi_apply _)
  have he : (fun ω => B ω ((v'+d:ℝ≥0):ℝ) - B ω (v':ℝ)) = fun ω => B ω u - B ω v := by
    ext ω
    change B ω (v+(u-v)) - B ω v = _
    rw [add_sub_cancel]
  have hi : IndepFun (fun ω => B ω u - B ω v) (past B v) μ := by
    rw [← he]
    exact hshift
  have hj : IndepFun (fun ω => (B ω u-B ω v, past B v ω)) T μ := by
    exact h.independent.comp (((measurable_pi_apply u).sub (measurable_pi_apply v)).prodMk
      (past_measurable measurable_id v)) measurable_id
  exact independent_pair (h.measurableB.eval.sub h.measurableB.eval) (past_measurable h.measurableB v)
    h.measurableT hi hj

def reset (i : ℕ) (v : ℝ) (z : ℕ → ℝ) (j : ℕ) := if j = i then v+1 else z j

theorem measurable_reset (i : ℕ) (v : ℝ) : Measurable (reset i v) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i <;> simp only [reset, h, ↓reduceIte]
  · exact measurable_const
  · exact measurable_pi_apply _

theorem independent_reset (h : DriverLaw μ B T c) (i : ℕ) (v : ℝ) :
    IndepFun (fun ω => T ω i) (fun ω => (reset i v (T ω), B ω)) μ := by
  let I : Set ℕ := {i}
  let J : Set ℕ := {j | j ≠ i}
  let back (z : J → ℝ) (j : ℕ) := if hj : j = i then v+1 else z ⟨j, hj⟩
  have hb : Measurable back := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i <;> simp only [back, hj, ↓reduceDIte]
    · exact measurable_const
    · exact measurable_pi_apply _
  have hd : Disjoint I J := Set.disjoint_left.mpr fun _ hi hj => hj hi
  have ht := h.clocks.indepFun_set I J hd (fun _ => h.measurableT.eval)
  have hi : IndepFun (fun ω => T ω i) (fun ω => reset i v (T ω)) μ := by
    have ht' := ht.comp (measurable_pi_apply (⟨i, rfl⟩ : I)) hb
    convert ht' using 1
    · rfl
    funext ω j
    by_cases hj : j = i <;> simp [Function.comp, back, reset, hj]
  have hj : IndepFun (fun ω => (T ω i, reset i v (T ω))) B μ :=
    h.independent.symm.comp ((measurable_pi_apply _).prodMk (measurable_reset i v)) measurable_id
  exact independent_pair h.measurableT.eval ((measurable_reset i v).comp h.measurableT)
    h.measurableB hi hj

def tick (d t w : ℝ) := d * ((if t ≤ w then 1 else 0) - d*w)

def jumps (I : Finset ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (w : ℝ) :=
  ∑ i ∈ I, tick (c i) (z i) w

def signal (I : Finset ℕ) (c : ℕ → ℝ) (a : ℝ) (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ)
    (ω : Ω) (w : ℝ) := -(a*B ω w + jumps I c (T ω) w)

theorem measurable_tick (d w : ℝ) : Measurable (fun t => tick d t w) :=
  measurable_const.mul
    ((Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const).sub measurable_const)

theorem measurable_jumps (I : Finset ℕ) (c : ℕ → ℝ) (w : ℝ) :
    Measurable (fun z => jumps I c z w) :=
  I.measurable_fun_sum fun _ _ => (measurable_tick _ _).comp (measurable_pi_apply _)

theorem tick_right (d t w : ℝ) : ContinuousWithinAt (tick d t) (Set.Ici w) w := by
  have hr : ContinuousWithinAt (fun v : ℝ => if t ≤ v then (1:ℝ) else 0) (Set.Ici w) w := by
    by_cases h : t ≤ w
    · exact (continuousWithinAt_const (b := (1:ℝ))).congr
        (fun v hv => ite_eq_left (h.trans hv)) (ite_eq_left h)
    · refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [(eventually_lt_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with v hv
      exact ite_eq_right (not_le.mpr hv)
  exact continuousWithinAt_const.mul (hr.sub (continuousWithinAt_const.mul continuousWithinAt_id))

theorem jumps_right (I : Finset ℕ) (c z : ℕ → ℝ) (w : ℝ) :
    ContinuousWithinAt (jumps I c z) (Set.Ici w) w :=
  tendsto_finsetSum I (fun _ _ => tick_right _ _ _)

omit [IsProbabilityMeasure μ] in
theorem signal_right (h : DriverLaw μ B T c) (I : Finset ℕ) (a : ℝ) (ω : Ω) (w : ℝ) :
    ContinuousWithinAt (signal I c a B T ω) (Set.Ici w) w :=
  ((continuousWithinAt_const.mul (h.continuousB ω).continuousWithinAt).add
    (jumps_right _ _ _ _)).neg

def watch (I : Finset ℕ) (c : ℕ → ℝ) (a v : ℝ)
    (p : (ℝ → ℝ) × (ℕ → ℝ)) (w : ℝ) :=
  -(a*p.1 w + jumps I c p.2 (max 0 (min v w)))

theorem measurable_watch (I : Finset ℕ) (c : ℕ → ℝ) (a v : ℝ) :
    Measurable (watch I c a v) :=
  Measurable.of_eval fun _ => ((measurable_const.mul measurable_fst.eval).add
    ((measurable_jumps _ _ _).comp measurable_snd)).neg

theorem integrable_tick (h : DriverLaw μ B T c) (i : ℕ) (u : ℝ) :
    Integrable (fun ω => tick (c i) (T ω i) u) μ := by
  have hs : MeasurableSet {ω | T ω i ≤ u} := measurableSet_le h.measurableT.eval measurable_const
  exact (((integrable_const (1:ℝ)).indicator hs).sub (integrable_const _)).const_mul _

theorem tick_integral (h : DriverLaw μ B T c) (E : Set Ω) (i : ℕ) (u : ℝ) :
    (∫ ω in E, tick (c i) (T ω i) u ∂μ) =
      c i * (μ.real E * (1 - c i*u) - μ.real ({ω | u < T ω i} ∩ E)) := by
  let S := {ω | u < T ω i}
  have hs : MeasurableSet S := measurableSet_lt measurable_const h.measurableT.eval
  have he : (fun ω => tick (c i) (T ω i) u) =
      fun ω => c i * ((1 - c i*u) - S.indicator (fun _ => (1:ℝ)) ω) := by
    funext ω
    by_cases ht : T ω i ≤ u
    · simp [tick, S, Set.indicator, ht, not_lt.mpr ht]
    · simp [tick, S, Set.indicator, ht, lt_of_not_ge ht]
  rw [he, integral_const_mul, integral_sub (integrable_const _)
    ((integrable_const _).indicator hs), setIntegral_indicator hs, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, Set.inter_comm]

theorem reset_jumps {z : ℕ → ℝ} {i : ℕ} (hv : 0 ≤ v) (hz : v < z i)
    (I : Finset ℕ) (c : ℕ → ℝ) (w : ℝ) :
    jumps I c (reset i v z) (max 0 (min v w)) = jumps I c z (max 0 (min v w)) := by
  have hw : max 0 (min v w) ≤ v := max_le hv (min_le_left _ _)
  apply sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp [tick, reset, not_le.mpr (hw.trans_lt hz), not_le.mpr (hw.trans_lt (lt_add_one v))]
  · simp [reset, hj]

theorem past_survival (h : DriverLaw μ B T c) (hv : 0 ≤ v) (I : Finset ℕ)
    (a : ℝ) (A : Set (ℝ → ℝ)) (hA : MeasurableSet A) {i : ℕ} (hc : 0 < c i) :
    let E := (past (signal I c a B T) v) ⁻¹' A
    ∃ r : ℝ, ∀ u, v ≤ u → μ.real ({ω | u < T ω i} ∩ E) = Real.exp (-(u*c i)) * r := by
  let f (p : (ℕ → ℝ) × (ℝ → ℝ)) := watch I c a v (past id v p.2, p.1)
  have hf : Measurable f :=
    (measurable_watch _ _ _ _).comp (((past_measurable measurable_id _).comp
      measurable_snd).prodMk measurable_fst)
  let Y (ω : Ω) := (reset i v (T ω), B ω)
  refine ⟨μ.real (Y ⁻¹' (f ⁻¹' A)), fun u hvu => ?_⟩
  have he : {ω | u < T ω i} ∩ (past (signal I c a B T) v) ⁻¹' A =
      (fun ω => T ω i) ⁻¹' Set.Ioi u ∩ Y ⁻¹' (f ⁻¹' A) := by
    ext ω
    apply and_congr_right
    intro hω
    have eq : f (Y ω) = past (signal I c a B T) v ω := by
      funext w
      simp only [f, Y, watch, past, id, signal, reset_jumps hv (hvu.trans_lt hω)]
    exact (congrArg (fun z => z ∈ A) eq.symm).to_iff
  rw [he, independent_measure (independent_reset h i v) measurableSet_Ioi (hf hA)]
  exact congrArg (· * _) (h.survival i hc u (hv.trans hvu))

theorem past_tick (h : DriverLaw μ B T c) (hv : 0 ≤ v) (hvu : v ≤ u) (I : Finset ℕ)
    (a : ℝ) (A : Set (ℝ → ℝ)) (hA : MeasurableSet A) {i : ℕ} (hc : 0 ≤ c i) :
    let E := (past (signal I c a B T) v) ⁻¹' A
    (∫ ω in E, tick (c i) (T ω i) u ∂μ) ≤ (∫ ω in E, tick (c i) (T ω i) v ∂μ) := by
  intro E
  rw [tick_integral h E i u, tick_integral h E i v]
  rcases hc.eq_or_lt with hc | hc
  · simp [← hc]
  obtain ⟨r, hr⟩ := past_survival h hv I a A hA hc
  have hs : μ.real ({ω | u < T ω i} ∩ E) =
      Real.exp (-((u-v)*c i)) * μ.real ({ω | v < T ω i} ∩ E) := by
    rw [hr u hvu, hr v le_rfl, ← mul_assoc, ← Real.exp_add]
    ring_nf
  let q := μ.real ({ω | v < T ω i} ∩ E)
  have hq : 0 ≤ q := measureReal_nonneg
  have hle : q ≤ μ.real E := measureReal_mono Set.inter_subset_right
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [hs]
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((u-v)*c i))) hq
  have h₂ := mul_le_mul_of_nonneg_left hle (mul_nonneg (sub_nonneg.mpr hvu) hc.le)
  change μ.real E * _ - _ * q ≤ μ.real E * _ - q
  linarith

theorem past_brownian (h : DriverLaw μ B T c) (hv : 0 ≤ v) (hvu : v ≤ u) (I : Finset ℕ)
    (a : ℝ) (A : Set (ℝ → ℝ)) (hA : MeasurableSet A) :
    let E := (past (signal I c a B T) v) ⁻¹' A
    (∫ ω in E, B ω u ∂μ) = (∫ ω in E, B ω v ∂μ) := by
  have he := independent_integral (h.measurableB.eval.sub h.measurableB.eval)
    ((past_measurable h.measurableB v).prodMk h.measurableT) (independent_increment h hv hvu)
    ((measurable_watch I c a v) hA)
  have hu := hv.trans hvu
  simp only [Pi.sub_apply] at he
  rw [integral_sub (brownian_integrable h hu).integrableOn (brownian_integrable h hv).integrableOn,
    integral_sub (brownian_integrable h hu) (brownian_integrable h hv), brownian_mean h hu,
    brownian_mean h hv, sub_self, zero_mul] at he
  exact sub_eq_zero.mp he

theorem tick_mean (h : DriverLaw μ B T c) {i : ℕ} (hc : 0 ≤ c i) (hu : 0 ≤ u) :
    (∫ ω, tick (c i) (T ω i) u ∂μ) =
      c i * (1 - c i*u - Real.exp (-(u*c i))) := by
  rcases hc.eq_or_lt with hc | hc
  · simp [tick, ← hc]
  have hi := tick_integral h Set.univ i u
  simpa [h.survival i hc u hu] using hi

theorem tick_mean_le (h : DriverLaw μ B T c) {i : ℕ} (hc : 0 ≤ c i) (hu : 0 ≤ u) :
    (∫ ω, tick (c i) (T ω i) u ∂μ) ≤ 0 := by
  rw [tick_mean h hc hu]
  exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith [Real.add_one_le_exp (-(u*c i))])

theorem integrable_jumps (h : DriverLaw μ B T c) (I : Finset ℕ) (u : ℝ) :
    Integrable (fun ω => jumps I c (T ω) u) μ :=
  integrable_finsetSum I fun i _ => integrable_tick h i u

theorem signal_integral (h : DriverLaw μ B T c) (hu : 0 ≤ u) (I : Finset ℕ) (a : ℝ) (E : Set Ω) :
    (∫ ω in E, signal I c a B T ω u ∂μ) =
      -(a * (∫ ω in E, B ω u ∂μ) + ∑ i ∈ I, ∫ ω in E, tick (c i) (T ω i) u ∂μ) := by
  unfold signal
  rw [integral_neg, integral_add ((brownian_integrable h hu).const_mul _).integrableOn
    (integrable_jumps h I u).integrableOn, integral_const_mul]
  unfold jumps
  rw [integral_finsetSum I fun i _ => (integrable_tick h i u).integrableOn]

theorem signal_rising (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (I : Finset ℕ) (a : ℝ) :
    Rising μ (signal I c a B T) where
  measurable u _ := ((measurable_const.mul h.measurableB.eval).add
    ((measurable_jumps I c u).comp h.measurableT)).neg
  integrable u hu := (((brownian_integrable h hu).const_mul _).add (integrable_jumps h I u)).neg
  mean u hu := by
    have he := signal_integral h hu I a Set.univ
    simp only [Measure.restrict_univ, brownian_mean h hu, mul_zero, zero_add] at he
    rw [he]
    exact neg_nonneg.mpr (sum_nonpos fun i _ => tick_mean_le h (hc i) hu)
  inc v u hv hvu A hA := by
    rw [signal_integral h hv, signal_integral h (hv.trans hvu), past_brownian h hv hvu I a A hA]
    exact neg_le_neg (add_le_add le_rfl (sum_le_sum fun i _ => past_tick h hv hvu I a A hA (hc i)))

end Driver

end Entrance
