module

public import Entrance.Passage

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ → ℝ} {u v z : ℝ}

def past (X : Ω → ℝ → ℝ) (v : ℝ) (ω : Ω) (w : ℝ) := X ω (max 0 (min v w))

def hits (X : Ω → ℝ → ℝ) (z : ℝ) (D : Finset ℝ) :=
  {ω | ∃ v ∈ D, z < X ω v}

def crosses (X : Ω → ℝ → ℝ) (z u : ℝ) :=
  {ω | ∃ v ∈ Set.Icc (0:ℝ) u, z < X ω v}

def sample (u : ℝ) : Option ℚ → ℝ
  | none => u
  | some q => max 0 (min u q)

theorem sample_mem (hu : 0 ≤ u) (q : Option ℚ) : sample u q ∈ Set.Icc 0 u := by
  cases q with
  | none => exact ⟨hu, le_rfl⟩
  | some q => exact ⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩

omit [MeasurableSpace Ω] in
theorem crosses_iff {ω : Ω} (hu : 0 ≤ u)
    (hr : ∀ w ∈ Set.Icc (0:ℝ) u, ContinuousWithinAt (X ω) (Set.Ici w) w) :
    ω ∈ crosses X z u ↔ ∃ q, z < X ω (sample u q) := by
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases hw.2.eq_or_lt with hev | hw'
    · exact ⟨none, by simpa [sample, hev] using hz⟩
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hr w hw) _ (sub_pos.mpr hz)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hw' (lt_add_of_pos_right w hδ))
    obtain ⟨hqu, hqd⟩ := lt_min_iff.mp hq'
    refine ⟨some q, ?_⟩
    rw [sample, min_eq_right hqu.le, max_eq_right (hw.1.trans hq.le)]
    have hp := hd (Set.mem_Ici.mpr hq.le) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]; linarith)
    rw [Real.dist_eq, abs_lt] at hp
    linarith
  · rintro ⟨q, hq⟩
    exact ⟨_, sample_mem hu q, hq⟩

theorem crosses_measurable (hu : 0 ≤ u)
    (hm : ∀ w ∈ Set.Icc (0:ℝ) u, Measurable (fun ω => X ω w))
    (hr : ∀ ω w, w ∈ Set.Icc (0:ℝ) u → ContinuousWithinAt (X ω) (Set.Ici w) w) :
    MeasurableSet (crosses X z u) := by
  have he : crosses X z u = ⋃ q, {ω | z < X ω (sample u q)} := by
    ext ω
    rw [crosses_iff hu (hr ω), Set.mem_iUnion]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (hm _ (sample_mem hu q))

omit [MeasurableSpace Ω] in
theorem peak_event (hu : 0 ≤ u) (hb : ∀ ω, BddAbove (X ω '' Set.Icc 0 u)) :
    {ω | z < peak X u ω} = crosses X z u := by
  ext ω
  change z < sSup _ ↔ _
  rw [lt_csSup_iff (hb ω) ((Set.nonempty_Icc.mpr hu).image _)]
  simp [crosses]

theorem measurable_peak (hu : 0 ≤ u) (hb : ∀ ω, BddAbove (X ω '' Set.Icc 0 u))
    (hm : ∀ w ∈ Set.Icc (0:ℝ) u, Measurable (fun ω => X ω w))
    (hr : ∀ ω w, w ∈ Set.Icc (0:ℝ) u → ContinuousWithinAt (X ω) (Set.Ici w) w) :
    Measurable (peak X u) := by
  apply measurable_of_Ioi
  intro z
  change MeasurableSet {ω | z < peak X u ω}
  rw [peak_event hu hb]
  exact crosses_measurable hu hm hr

theorem crosses_bound {b : ℝ} (hu : 0 ≤ u)
    (hr : ∀ ω w, w ∈ Set.Icc (0:ℝ) u → ContinuousWithinAt (X ω) (Set.Ici w) w)
    (h : ∀ D : Finset ℝ, (∀ v ∈ D, v ∈ Set.Icc (0:ℝ) u) → μ.real (hits X z D) ≤ b) :
    μ.real (crosses X z u) ≤ b := by
  let F : Finset (Option ℚ) → Set Ω := fun S => hits X z (S.image (sample u))
  have hm : Monotone F := by
    rintro S R hSR ω ⟨w, hw, hw'⟩
    exact ⟨w, image_subset_image hSR hw, hw'⟩
  have he : crosses X z u = ⋃ S, F S := by
    ext ω
    rw [crosses_iff hu (hr ω), Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨{q}, _, mem_image.mpr ⟨q, mem_singleton_self _, rfl⟩, hq⟩
    · rintro ⟨S, w, hw, hzw⟩
      obtain ⟨q, _, rfl⟩ := mem_image.mp hw
      exact ⟨q, hzw⟩
  have hb := (measureReal_nonneg (μ := μ) (s := hits X z ∅)).trans
    (h ∅ fun _ hm => False.elim (notMem_empty _ hm))
  rw [he, measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hb,
    hm.measure_iUnion]
  refine iSup_le fun S => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hb).mpr
    (h (S.image (sample u)) ?_)
  intro w hw
  obtain ⟨q, _, rfl⟩ := mem_image.mp hw
  exact sample_mem hu q

theorem measurable_hits (D : Finset ℝ) (h : ∀ v ∈ D, Measurable (fun ω => X ω v)) :
    MeasurableSet (hits X z D) := by
  have he : hits X z D = ⋃ v ∈ D, {ω | z < X ω v} := by ext; simp [hits]
  rw [he]
  exact MeasurableSet.biUnion D.countable_toSet fun v hv => measurableSet_lt measurable_const (h v hv)

structure Rising (μ : Measure Ω) (X : Ω → ℝ → ℝ) : Prop where
  measurable : ∀ u, 0 ≤ u → Measurable (fun ω => X ω u)
  integrable : ∀ u, 0 ≤ u → Integrable (fun ω => X ω u) μ
  mean : ∀ u, 0 ≤ u → 0 ≤ ∫ ω, X ω u ∂μ
  inc : ∀ v u, 0 ≤ v → v ≤ u → ∀ A : Set (ℝ → ℝ), MeasurableSet A →
    (∫ ω in (past X v) ⁻¹' A, X ω v ∂μ) ≤ ∫ ω in (past X v) ⁻¹' A, X ω u ∂μ

omit [IsProbabilityMeasure μ] in
theorem Rising.test (hx : Rising μ X) (hv : 0 ≤ v) (hvu : v ≤ u)
    (D : Finset ℝ) (hD : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) v) (g : ℝ → ℝ)
    (hg : Measurable g) (z : ℝ) :
    let H := hits (fun ω w => g (X ω w)) z D
    (∫ ω in H, X ω v ∂μ) ≤ (∫ ω in H, X ω u ∂μ) ∧
    (∫ ω in Hᶜ, X ω v ∂μ) ≤ (∫ ω in Hᶜ, X ω u ∂μ) := by
  let A := hits (fun (x : ℝ → ℝ) w => g (x w)) z D
  have hA : MeasurableSet A := measurable_hits D fun w _ => hg.comp (measurable_pi_apply w)
  have he : hits (fun ω w => g (X ω w)) z D = (past X v) ⁻¹' A := by
    ext ω
    change (∃ w ∈ D, z < g (X ω w)) ↔ ∃ w ∈ D, z < g (X ω (max 0 (min v w)))
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    rw [min_eq_right (hD w hw).2, max_eq_right (hD w hw).1]
  dsimp only
  rw [he, ← Set.preimage_compl]
  exact ⟨hx.inc v u hv hvu A hA, hx.inc v u hv hvu _ hA.compl⟩

omit [MeasurableSpace Ω] in
private theorem hits_insert (v z : ℝ) (D : Finset ℝ) (X : Ω → ℝ → ℝ) :
    hits X z (insert v D) = hits X z D ∪ ({ω | z < X ω v} \ hits X z D) := by
  rw [Set.union_sdiff_self]
  ext ω
  simp only [hits, Set.mem_ofPred_eq, Set.mem_union, mem_insert]
  constructor
  · rintro ⟨w, hw, hzw⟩
    rcases hw with rfl | hw
    · exact Or.inr hzw
    · exact Or.inl ⟨_, hw, hzw⟩
  · rintro (⟨w, hw, hzw⟩ | hv)
    · exact ⟨w, Or.inr hw, hzw⟩
    · exact ⟨v, Or.inl rfl, hv⟩

theorem Rising.upper (hx : Rising μ X) (hu : 0 ≤ u)
    (D : Finset ℝ) (hD : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) u) :
    μ.real (hits X z D) * z ≤ ∫ ω in hits X z D, X ω u ∂μ := by
  induction D using Finset.induction_on_max generalizing u with
  | empty => simp [hits]
  | insert v D hmax ih =>
    obtain ⟨hv, hvu⟩ := hD v (mem_insert_self _ _)
    have hd : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) v := fun w hw =>
      ⟨(hD w (mem_insert_of_mem hw)).1, (hmax w hw).le⟩
    have hi : ∀ w ∈ insert v D, w ∈ Set.Icc (0:ℝ) v := by
      simp only [forall_mem_insert]
      exact ⟨⟨hv, le_rfl⟩, hd⟩
    refine le_trans ?_ (hx.test hv hvu _ hi id measurable_id z).1
    let H := hits X z D
    let E := {ω | z < X ω v} \ H
    have hH : MeasurableSet H := measurable_hits D fun w hw => hx.measurable _ (hd w hw).1
    have hE : MeasurableSet E := (measurableSet_lt measurable_const (hx.measurable v hv)).diff hH
    have hF := hx.integrable _ hv
    have hinc : μ.real E * z ≤ ∫ ω in E, X ω v ∂μ := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _).integrableOn hF.integrableOn hE
        fun ω hω => le_of_lt hω.1
    dsimp only [id]
    rw [hits_insert, measureReal_union Set.disjoint_sdiff_right hE, add_mul,
      setIntegral_union Set.disjoint_sdiff_right hE hF.integrableOn hF.integrableOn]
    exact add_le_add (ih hv hd) hinc

theorem Rising.lower (hx : Rising μ X) (hu : 0 ≤ u)
    (D : Finset ℝ) (hD : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) u) :
    let H := hits (fun ω w => -X ω w) z D
    μ.real H * z ≤ ∫ ω in Hᶜ, X ω u ∂μ := by
  induction D using Finset.induction_on_max generalizing u with
  | empty => simpa [hits] using hx.mean u hu
  | insert v D hmax ih =>
    obtain ⟨hv, hvu⟩ := hD v (mem_insert_self _ _)
    have hd : ∀ w ∈ D, w ∈ Set.Icc (0:ℝ) v := fun w hw =>
      ⟨(hD w (mem_insert_of_mem hw)).1, (hmax w hw).le⟩
    have hi : ∀ w ∈ insert v D, w ∈ Set.Icc (0:ℝ) v := by
      simp only [forall_mem_insert]
      exact ⟨⟨hv, le_rfl⟩, hd⟩
    refine le_trans ?_ (hx.test hv hvu _ hi Neg.neg measurable_id.neg z).2
    let H := hits (fun ω w => -X ω w) z D
    let E := {ω | z < -X ω v} \ H
    have hH : MeasurableSet H := measurable_hits D fun w hw => (hx.measurable _ (hd w hw).1).neg
    have hE : MeasurableSet E := (measurableSet_lt measurable_const (hx.measurable v hv).neg).diff hH
    have hF := hx.integrable _ hv
    have hinc : (∫ ω in E, X ω v ∂μ) ≤ μ.real E * (-z) := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on hF.integrableOn (integrable_const _).integrableOn hE
        fun ω hω => (le_neg.mpr (le_of_lt hω.1))
    have hsplit : Hᶜ = (H ∪ E)ᶜ ∪ E := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_union, E, Set.mem_sdiff]
      tauto
    have hdis : Disjoint (H ∪ E)ᶜ E := Set.disjoint_left.mpr fun _ h₁ h₂ => h₁ (Or.inr h₂)
    have hprev : μ.real H * z ≤ ∫ ω in Hᶜ, X ω v ∂μ := ih hv hd
    rw [hsplit, setIntegral_union hdis hE hF.integrableOn hF.integrableOn] at hprev
    rw [hits_insert, measureReal_union Set.disjoint_sdiff_right hE, add_mul]
    change μ.real H * z + μ.real E * z ≤ ∫ ω in (H ∪ E)ᶜ, X ω v ∂μ
    linarith

/-- The tangent to the exponential at the threshold suffices on the crossing event. -/
theorem Rising.maximal (hx : Rising μ X) (hu : 0 ≤ u)
    (hr : ∀ ω w, w ∈ Set.Icc (0:ℝ) u → ContinuousWithinAt (X ω) (Set.Ici w) w)
    {θ : ℝ} (hθ : 0 < θ) (he : Integrable (fun ω => Real.exp (θ*X ω u)) μ) :
    μ.real (crosses X z u) ≤ Real.exp (-θ*z) * ∫ ω, Real.exp (θ*X ω u) ∂μ := by
  refine crosses_bound hu hr fun D hD => ?_
  let H := hits X z D
  have hi := hx.integrable _ hu
  have hT : (∫ ω in H, θ*X ω u + (1-θ*z) ∂μ) ≤
      ∫ ω in H, Real.exp (-θ*z) * Real.exp (θ*X ω u) ∂μ := by
    refine setIntegral_mono ((hi.const_mul _).add (integrable_const _)).integrableOn
      (he.const_mul _).integrableOn fun ω => ?_
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-θ*z+θ*X ω u)]
  rw [integral_add (hi.const_mul _).integrableOn (integrable_const _).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul, integral_const_mul] at hT
  have hs : μ.real H * z ≤ ∫ ω in H, X ω u ∂μ := hx.upper hu D hD
  refine le_trans ?_ (hT.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral he
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)) (Real.exp_pos _).le))
  change μ.real H ≤ _
  linarith [mul_le_mul_of_nonneg_left hs hθ.le]

/-- Applying the grid inequalities to the crossing event and its complement
controls the absolute maximum by the terminal absolute moment. -/
theorem Rising.absolute (hx : Rising μ X) (hu : 0 ≤ u)
    (hr : ∀ ω w, w ∈ Set.Icc (0:ℝ) u → ContinuousWithinAt (X ω) (Set.Ici w) w)
    (hz : 0 < z) :
    μ.real (crosses (fun ω w => |X ω w|) z u) ≤ (2 * ∫ ω, |X ω u| ∂μ) / z := by
  refine crosses_bound hu (fun ω w hw => (hr ω w hw).abs) fun D hD => ?_
  let H := hits X z D
  let F := hits (fun ω w => -X ω w) z D
  have hsub : hits (fun ω w => |X ω w|) z D ⊆ H ∪ F := by
    rintro ω ⟨w, hw, hw'⟩
    rcases lt_max_iff.mp (show z < max (X ω w) (-X ω w) by rwa [← abs_eq_max_neg]) with h|h
    · exact Or.inl ⟨w, hw, h⟩
    · exact Or.inr ⟨w, hw, h⟩
  have hi := hx.integrable _ hu
  have hs (E : Set Ω) : (∫ ω in E, X ω u ∂μ) ≤ ∫ ω, |X ω u| ∂μ :=
    (setIntegral_mono hi.integrableOn hi.abs.integrableOn (fun ω => le_abs_self _)).trans
      (setIntegral_le_integral hi.abs (Eventually.of_forall fun ω => abs_nonneg _))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [le_div_iff₀ hz, add_mul, two_mul]
  exact add_le_add ((hx.upper hu D hD).trans (hs H)) ((hx.lower hu D hD).trans (hs Fᶜ))

end Driver

end Entrance
