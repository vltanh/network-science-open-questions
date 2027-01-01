module

public import Entrance.TerminalStrip

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

/-- Increments from v, using the constant extension at negative lags. -/
def shifted (B : Ω → ℝ → ℝ) (v : ℝ) (ω : Ω) (w : ℝ) :=
  B ω (v + max 0 w) - B ω v

theorem shifted_meas (h : DriverLaw μ B T c) (v : ℝ) : Measurable (shifted B v) :=
  Measurable.of_eval fun _ => h.measurableB.eval.sub h.measurableB.eval

theorem shifted_law [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) (hv : 0 ≤ v) :
    DriverLaw μ (shifted B v) (fun _ _ => 0) (fun _ => 0) := by
  refine pureLaw (shifted_meas h v) ?_ ?_
  · intro ω
    have := h.continuousB ω
    unfold shifted
    fun_prop
  · have he : (fun w : ℝ≥0 => fun ω => shifted B v ω w) =
        (fun w : ℝ≥0 => fun ω => B ω (((NNReal.mk v hv)+w:ℝ≥0):ℝ) - B ω v) := by
      ext w ω
      simp [shifted]
    rw [he]
    exact h.brownian.shift ⟨v,hv⟩

theorem neg_law [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) :
    DriverLaw μ (fun ω w => -B ω w) (fun _ _ => 0) (fun _ => 0) :=
  pureLaw (Measurable.of_eval fun _ => h.measurableB.eval.neg)
    (fun ω => (h.continuousB ω).neg) h.brownian.neg

theorem split_path (h : DriverLaw μ B T c) (hv : 0 ≤ v) :
    IndepFun (shifted B v) (past B v) μ := by
  let t := NNReal.mk v hv
  let j (w : ℝ) : Set.Iic t := ⟨⟨max 0 (min v w), le_max_left _ _⟩,
    max_le hv (min_le_left _ _)⟩
  let d (w : ℝ) := NNReal.mk (max 0 w) (le_max_left _ _)
  exact (h.brownian.indepFun_shift t).comp
    (Measurable.of_eval (f := fun (x : ℝ≥0 → ℝ) w => x (d w)) fun _ => measurable_pi_apply _)
    (Measurable.of_eval (f := fun (x : Set.Iic t → ℝ) w => x (j w)) fun _ => measurable_pi_apply _)

theorem split_value (h : DriverLaw μ B T c) (hv : 0 ≤ v) :
    IndepFun (shifted B v) (fun ω => B ω v) μ := by
  have he : (fun ω => B ω v) = (fun b : ℝ → ℝ => b v) ∘ past B v := by
    ext
    simp [past, max_eq_right hv]
  rw [he]
  exact (split_path h hv).comp measurable_id (measurable_pi_apply _)

theorem avoids_past [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) (hv : 0 < v)
    {F : (ℝ → ℝ) → ℝ} (hF : Measurable F) :
    ∀ᵐ ω ∂μ, F (shifted B v ω) ≠ B ω v := by
  let X := F ∘ shifted B v
  let Y := fun ω => B ω v
  have hx : Measurable X := hF.comp (shifted_meas h v)
  have hy : Measurable Y := h.measurableB.eval
  have hind : IndepFun X Y μ := (split_value h hv.le).comp hF measurable_id
  have hl : μ.map Y = gaussianReal 0 (NNReal.mk v hv.le) := (h.brownian.hasLaw_eval (NNReal.mk v hv.le)).map_eq
  let E := {p : ℝ × ℝ | p.1 = p.2}
  have he : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff, show {ω | ¬ F (shifted B v ω) ≠ B ω v} = (fun ω => (X ω, Y ω)) ⁻¹' E by
    ext ω; simp [X,Y,E]]
  rw [← Measure.map_apply (hx.prodMk hy) he,
    hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hl, Measure.prod_apply he]
  have := nullSingletonClass_gaussianReal (μ := 0)
    (show NNReal.mk v hv.le ≠ 0 from ne_of_gt hv)
  have hsingle (x : ℝ) : Prod.mk x ⁻¹' E = {x} := by ext; simp [E, eq_comm]
  simp [hsingle]

def afterValue (t s u v : ℝ) (b : ℝ → ℝ) :=
  (⨆ q : Option ℚ, let w := sample (u-v) q; -(b w + t*(v+w) - (v+w)^2/2)) - s

theorem measurable_after (t s u v : ℝ) : Measurable (afterValue t s u v) := by
  refine Measurable.sub (Measurable.iSup fun i => ?_) measurable_const
  dsimp
  fun_prop

theorem sampled_sup {X : ℝ → ℝ} (hc : Continuous X) (hu : 0 ≤ u) :
    (⨆ q : Option ℚ, X (sample u q)) = sSup (X '' Set.Icc 0 u) := by
  have hb := isCompact_Icc.bddAbove_image (K := Set.Icc (0:ℝ) u) hc.continuousOn
  have hd : BddAbove (Set.range fun q => X (sample u q)) := by
    refine hb.mono ?_
    rintro _ ⟨q,rfl⟩
    exact ⟨_,sample_mem hu q,rfl⟩
  apply eq_of_forall_lt_iff
  intro r
  rw [lt_ciSup_iff hd, lt_csSup_iff hb ((Set.nonempty_Icc.mpr hu).image _)]
  have he := crosses_iff (X := fun _ : Unit => X) (ω := ()) (z := r) hu
    (fun _ _ => hc.continuousWithinAt)
  simpa [crosses] using he.symm

theorem after_eq (h : DriverLaw μ B T c) {t s w : ℝ} {ω : Ω} (hv : 0 < v)
    (hw : w ∈ Set.Icc v u) (hm : ∀ l ∈ Set.Icc (0:ℝ) u, basePath B t ω l ≤ s)
    (he : basePath B t ω w = s) :
    afterValue t s u v (shifted B v ω) = B ω v := by
  let X := fun y => -(shifted B v ω y + t*(v+y) - (v+y)^2/2)
  have hc : Continuous X := by
    have := h.continuousB ω
    unfold X shifted
    fun_prop
  have hi (y : ℝ) (hy : 0 ≤ y) : X y = basePath B t ω (v+y) + B ω v := by
    unfold X shifted basePath
    rw [max_eq_right hy]
    ring
  have hs : sSup (X '' Set.Icc 0 (u-v)) = s + B ω v := by
    have hw' : w-v ∈ Set.Icc (0:ℝ) (u-v) := ⟨sub_nonneg.mpr hw.1, sub_le_sub_right hw.2 _⟩
    apply le_antisymm
    · refine csSup_le ((Set.nonempty_Icc.mpr (hw'.1.trans hw'.2)).image _) ?_
      rintro _ ⟨y,hy,rfl⟩
      rw [hi y hy.1]
      exact add_le_add_left (hm _ ⟨add_nonneg hv.le hy.1, by linarith [hy.2]⟩) _
    · apply le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn)
      exact ⟨_,hw',by rw [hi _ hw'.1, add_sub_cancel, he]⟩
  change (⨆ q : Option ℚ, X (sample (u-v) q)) - s = _
  rw [sampled_sup hc (sub_nonneg.mpr (hw.1.trans hw.2)), hs, add_sub_cancel_left]

theorem avoids_level [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {s : ℝ} (hs : 0 < s) (t : ℝ) (hu : 0 < u) :
    ∀ᵐ ω ∂μ, peak (basePath B t) u ω ≠ s := by
  let v (n : ℕ) := (1:ℝ)/(n+1)
  have ha : ∀ᵐ ω ∂μ, ∀ n, afterValue t s u (v n) (shifted B (v n) ω) ≠ B ω (v n) :=
    ae_all_iff.mpr fun n => avoids_past h (by unfold v; positivity) (measurable_after _ _ _ _)
  filter_upwards [ha,h.brownian.eval_zero_ae_eq_zero] with ω hω h₀
  intro he
  have hc : Continuous (basePath B t ω) := by
    have := h.continuousB ω
    unfold basePath
    fun_prop
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hu.le)
    hc.continuousOn
  have hw' : basePath B t ω w = s := by
    rw [← he]
    exact (IsGreatest.csSup_eq (show IsGreatest (basePath B t ω '' Set.Icc 0 u)
      (basePath B t ω w) from ⟨⟨w,hw,rfl⟩,by rintro _ ⟨l,hl,rfl⟩; exact hm hl⟩)).symm
  have hw₀ : 0 < w := by
    refine lt_of_le_of_ne hw.1 ?_
    intro h0
    change B ω 0 = 0 at h₀
    rw [← h0] at hw'
    simp [basePath,h₀] at hw'
    exact hs.ne hw'
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hw₀)).exists
  exact hω n (after_eq h (by unfold v; positivity) ⟨hn.le,hw.2⟩
    (fun _ hl => (hm hl).trans hw'.le) hw')

end Wiener
end Entrance
