module

public import Entrance.InverseLevel

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open Driver Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {t u s : ℝ}

variable {T : Ω → ℕ → ℝ} {p : ℕ → ℝ} {a b c d e : ℝ}

/-- The gap between the observation intervals supplies an independent diffuse increment. -/
theorem increment_ne (h : DriverLaw μ B T p) (hc : 0 ≤ c) (hd : c < d)
    {X : Ω → ℝ} (hm : Measurable X)
    (hi : IndepFun X (fun ω => B ω d - B ω c) μ) :
    ∀ᵐ ω ∂μ, X ω ≠ B ω d - B ω c := by
  let Y := fun ω => B ω d - B ω c
  have hy : Measurable Y := h.measurableB.eval.sub h.measurableB.eval
  have hl : μ.map Y = gaussianReal 0 (nndist d c) :=
    (h.brownian.hasLaw_sub ⟨d,hc.trans hd.le⟩ ⟨c,hc⟩).map_eq
  let E := {z : ℝ × ℝ | z.1 = z.2}
  have he : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff, show {ω | ¬ X ω ≠ B ω d - B ω c} = (fun ω => (X ω,Y ω)) ⁻¹' E by
    ext; simp [E,Y]]
  change IndepFun X Y μ at hi
  rw [← Measure.map_apply (hm.prodMk hy) he, hi.map_prod_eq_prod_map_map
    hm.aemeasurable hy.aemeasurable, hl, Measure.prod_apply he]
  have := nullSingletonClass_gaussianReal (μ := 0)
    (show nndist d c ≠ 0 from mt nndist_eq_zero.mp hd.ne')
  have hsingle (x : ℝ) : Prod.mk x ⁻¹' E = {x} := by ext; simp [E, eq_comm]
  simp [hsingle]

theorem independent_gap (h : DriverLaw μ B T p) (hc : 0 ≤ c) (hd : c < d) :
    IndepFun (fun ω => B ω d - B ω c) (fun ω => (past B c ω, shifted B d ω)) μ := by
  have hd' := hc.trans hd.le
  have h₁ : IndepFun (fun ω => B ω d - B ω c) (past B c) μ :=
    (independent_increment h hc hd.le).comp measurable_id measurable_fst
  have h₂ : IndepFun (fun ω => (B ω d - B ω c, past B c ω)) (shifted B d) μ := by
    let J := fun z : ℝ → ℝ => (z d - z c, past id c z)
    have hj : Measurable J :=
      ((measurable_pi_apply d).sub (measurable_pi_apply c)).prodMk (past_measurable measurable_id c)
    have he : (fun ω => (B ω d - B ω c, past B c ω)) = J ∘ past B d := by
      ext ω
      · simp [J,past, min_eq_right hd.le,max_eq_right hc,max_eq_right hd']
      · simp [J,past, min_eq_right (show max 0 (min c _) ≤ d from
          max_le hd' ((min_le_left _ _).trans hd.le))]
    rw [he]
    exact (split_path h hd').symm.comp hj measurable_id
  exact independent_pair (h.measurableB.eval.sub h.measurableB.eval)
    (past_measurable h.measurableB c) (shifted_meas h d) h₁ h₂

def initial (t c : ℝ) (z : ℝ → ℝ) := afterValue t 0 c 0 z + z c

omit [IsProbabilityMeasure μ] in
theorem initial_eq (h : DriverLaw μ B T p) (t : ℝ) (hc : 0 ≤ c) (ω : Ω) :
    initial t c (past B c ω) = running (basePath B t ω) c + B ω c := by
  have hf : Continuous (basePath B t ω) := by
    have := h.continuousB ω
    unfold basePath
    fun_prop
  unfold initial afterValue running
  rw [sub_zero,sub_zero,← sampled_sup hf hc]
  congr 1
  · refine iSup_congr fun q => ?_
    obtain ⟨hs,hs'⟩ := Driver.sample_mem hc q
    simp only [basePath,past,zero_add,min_eq_right hs',max_eq_right hs]
  · simp [past,max_eq_right hc]

def separated (B : Ω → ℝ → ℝ) (t c d e : ℝ) (ω : Ω) :=
  afterValue t 0 e d (shifted B d ω) - initial t c (past B c ω) ≠ B ω d - B ω c

theorem separated_ae (h : DriverLaw μ B T p) (t e : ℝ) (hc : 0 ≤ c) (hd : c < d) :
    ∀ᵐ ω ∂μ, separated B t c d e ω := by
  let g := fun z : (ℝ → ℝ) × (ℝ → ℝ) => afterValue t 0 e d z.2 - initial t c z.1
  have hinit : Measurable (initial t c) :=
    (measurable_after t 0 c 0).add (measurable_pi_apply c)
  have hg : Measurable g := ((measurable_after t 0 e d).comp measurable_snd).sub
    (hinit.comp measurable_fst)
  let pair := fun ω => (past B c ω,shifted B d ω)
  have hm : Measurable pair := (past_measurable h.measurableB c).prodMk (shifted_meas h d)
  change ∀ᵐ ω ∂μ, (g ∘ pair) ω ≠ B ω d - B ω c
  refine increment_ne h hc hd (hg.comp hm) ?_
  exact (independent_gap h hc hd).symm.comp hg measurable_id

/-- A flat stretch of the running maximum contains no interior contact. -/
theorem interior (h : DriverLaw μ B T p) (t : ℝ) :
    ∀ᵐ ω ∂μ, ∀ a b : ℝ, 0 ≤ a → a < b →
      running (basePath B t ω) a = running (basePath B t ω) b →
      ∀ u ∈ Set.Ioo a b, basePath B t ω u < running (basePath B t ω) a := by
  have hg : ∀ᵐ ω ∂μ, ∀ c d e : ℚ, 0 ≤ (c:ℝ) → (c:ℝ) < d →
      separated B t c d e ω := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => ae_all_iff.mpr fun e => ?_
    by_cases hcd : 0 ≤ (c:ℝ) ∧ (c:ℝ) < d
    · exact (separated_ae h t e hcd.1 hcd.2).mono fun _ hω _ _ => hω
    · exact Eventually.of_forall fun _ hc hd => (hcd ⟨hc,hd⟩).elim
  filter_upwards [hg] with ω hω a b ha hab he u hu
  have hf : Continuous (basePath B t ω) := by
    have := h.continuousB ω
    unfold basePath
    fun_prop
  let f := basePath B t ω
  have hr : f u ≤ running f a := (running_upper hf (ha.trans hu.1.le) hu.2.le).trans_eq he.symm
  apply lt_of_le_of_ne hr
  intro hfu
  obtain ⟨c,hac,hcu⟩ := exists_rat_btwn hu.1
  obtain ⟨d,hcd,hdu⟩ := exists_rat_btwn hcu
  obtain ⟨e,hue,heb⟩ := exists_rat_btwn hu.2
  have hc := ha.trans hac.le
  have hc' : running f c = running f a := le_antisymm
    ((running_mono hf hc (hcu.le.trans hu.2.le)).trans_eq he.symm) (running_mono hf ha hac.le)
  have hle : ∀ w ∈ Set.Icc (0:ℝ) (e:ℝ), f w ≤ running f a := by
    intro w hw
    exact (running_upper hf hw.1 (hw.2.trans heb.le)).trans_eq he.symm
  have hh := after_eq h (lt_of_le_of_lt hc hcd) (show u ∈ Set.Icc (d:ℝ) (e:ℝ) from
    ⟨hdu.le,hue.le⟩) hle hfu
  have hw : afterValue t 0 e d (shifted B d ω) - running f a = B ω d := by
    simpa only [afterValue,sub_zero] using hh
  apply hω c d e hc hcd
  rw [initial_eq h t hc ω, hc']
  linarith

end Inverse

open Inverse

/-- The continuous path has strict excursion interiors. See `lem:regular`. -/
theorem regularBase (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ) :
    (∀ᵐ ω ∂μ, RegularPath (basePath B t ω) ∧
      Tendsto (fun s => passage (basePath B t ω) s / s) atTop (𝓝 0)) ∧
    ∀ s : ℝ, 0 < s → Measurable (fun ω => passage (basePath B t ω) s) := by
  have h := Wiener.pureLaw hm hc hb
  refine ⟨?_,fun s _ => inverse_meas h t s⟩
  filter_upwards [small_inverse hm hc hb,interior h t,hb.eval_zero_ae_eq_zero] with ω hg hi h0
  have hf : Continuous (basePath B t ω) := by
    have := hc ω
    unfold basePath
    fun_prop
  have hs := sublinear_of_small (hc ω) hg
  have hp := parabolic_growth hs t
  refine ⟨⟨hf,?_,grows hp,spread hs t,hi⟩,passage_slow hf hp⟩
  change B ω 0 = 0 at h0
  simp [basePath,h0]

end Forward
end Entrance
