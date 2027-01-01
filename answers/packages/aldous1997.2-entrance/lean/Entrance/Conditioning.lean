module

public import Entrance.Series

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u : ℝ}

theorem standard_tail (r : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi r) = normalTail r := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
  have hnon : 0 ≤ ∫ y in Set.Ioi r, gaussianPDFReal 0 1 y :=
    integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _
  rw [ENNReal.toReal_ofReal hnon, normalTail, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  ring_nf

omit [IsProbabilityMeasure μ] in
theorem standard_law (h : DriverLaw μ B T c) (hu : 0 < u) :
    μ.map (fun ω => -B ω u / Real.sqrt u) = gaussianReal 0 1 := by
  have he := (gaussianReal_div_const (gaussianReal_neg (h.brownian.hasLaw_eval (NNReal.mk u hu.le)))
    (Real.sqrt u)).map_eq
  have hv : NNReal.mk u hu.le / NNReal.mk ((Real.sqrt u)^2) (sq_nonneg _) = 1 := by
    ext
    change u / Real.sqrt u ^ 2 = 1
    rw [Real.sq_sqrt hu.le, div_self hu.ne']
  rw [hv, neg_zero, zero_div] at he
  exact he

theorem split_normal {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y μ) (hy' : μ.map Y = gaussianReal 0 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    μ.real {ω | g (X ω) < Y ω} = ∫ ω, normalTail (g (X ω)) ∂μ := by
  let A := {p : ℝ × ℝ | g p.1 < p.2}
  have hm : MeasurableSet A := measurableSet_lt (hg.comp measurable_fst) measurable_snd
  let ν := gaussianReal 0 1
  have hf : Measurable (fun x => ν (Prod.mk x ⁻¹' A)) := measurable_measure_prodMk_left hm
  have he : (fun ω => normalTail (g (X ω))) =
      fun ω => (ν (Prod.mk (X ω) ⁻¹' A)).toReal := by
    funext ω
    exact (standard_tail _).symm
  rw [he, ← integral_map hx.aemeasurable hf.ennreal_toReal.aestronglyMeasurable,
    integral_toReal hf.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _),
    ← Measure.prod_apply hm]
  unfold ν
  rw [← hy', ← hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    Measure.map_apply (hx.prodMk hy) hm]
  rfl

def branch (S : Set ℕ) (z : ℕ → ℝ) (i : ℕ) := if i ∈ S then z i else 0

theorem branch_measurable (S : Set ℕ) : Measurable (branch S) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S <;> simp only [branch, hi, ↓reduceIte]
  · exact measurable_pi_apply _
  · exact measurable_const

omit [IsProbabilityMeasure μ] in
theorem independent_branches (h : DriverLaw μ B T c) (S : Set ℕ) :
    IndepFun (fun ω => branch S (T ω)) (fun ω => branch Sᶜ (T ω)) μ := by
  let back (R : Set ℕ) (z : R → ℝ) (i : ℕ) := if hi : i ∈ R then z ⟨i, hi⟩ else 0
  have hb (R : Set ℕ) : Measurable (back R) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ R <;> simp only [back, hi, ↓reduceDIte]
    · exact measurable_pi_apply _
    · exact measurable_const
  have he (R : Set ℕ) : (fun ω => branch R (T ω)) = back R ∘
      (fun ω (j : R) => T ω j) := by
    funext ω i
    by_cases hi : i ∈ R <;> simp [branch, back, Function.comp, hi]
  rw [he S, he Sᶜ]
  exact (h.clocks.indepFun_set S Sᶜ disjoint_compl_right
    (fun _ => h.measurableT.eval)).comp (hb S) (hb Sᶜ)

def tailValue (c : ℕ → ℝ) (m : ℕ) (u : ℝ) (z : ℕ → ℝ) :=
  liminf (fun k => jumps (range (jumpCut c k) \ range m) c z u) atTop

theorem measurable_tail (c : ℕ → ℝ) (m : ℕ) (u : ℝ) : Measurable (tailValue c m u) :=
  Measurable.liminf fun _ => measurable_jumps _ _ _

omit [MeasurableSpace Ω] in
theorem tail_eq (hs : Summable (fun i => c i ^ 3)) (hg : ∀ ω, controlled c T ω)
    (m : ℕ) (hu : 0 ≤ u) :
    (fun ω => jumpSum c T ω u - jumpPrefix c T m ω u) =
      tailValue c m u ∘ (fun ω => branch (↑(range m) : Set ℕ)ᶜ (T ω)) := by
  funext ω
  have ht := (cut_limit (hg ω) hu).sub_const (jumpPrefix c T m ω u)
  refine Eq.symm (Tendsto.liminf_eq (ht.congr' ?_))
  filter_upwards [(cut_strict hs).tendsto_atTop.eventually (eventually_ge_atTop m)] with k hk
  rw [← jumps_difference T c hk]
  refine sum_congr rfl fun i hi => ?_
  have hnot : i ∈ (↑(range m) : Set ℕ)ᶜ := (mem_sdiff.mp hi).2
  simp only [branch, hnot, ↓reduceIte]

def survived (c : ℕ → ℝ) (m : ℕ) (u : ℝ) :=
  {z : ℕ → ℝ | ∀ i ∈ range m, c i = 0 ∨ u < z i}

theorem survived_measurable (c : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    MeasurableSet (survived c m u) := by
  unfold survived
  simp_rw [Set.ofPred_forall, Set.ofPred_or]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).union (measurableSet_lt measurable_const (measurable_pi_apply _))

omit [MeasurableSpace Ω] in
theorem no_prefix_eq (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (m : ℕ) (u : ℝ) :
    noPrefix c T m u = (fun ω => branch (range m) (T ω)) ⁻¹' survived c m u := by
  ext ω
  simp only [noPrefix, survived, Set.mem_ofPred_eq, Set.mem_preimage]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [branch, mem_coe, hi, ↓reduceIte]

theorem no_prefix_prob (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (m : ℕ) (hu : 0 ≤ u) :
    μ.real (noPrefix c T m u) = Real.exp (-(u * ∑ i ∈ range m, c i)) := by
  let R (i : ℕ) := {t : ℝ | c i = 0 ∨ u < t}
  have hr (i : ℕ) : MeasurableSet (R i) := by
    rw [show R i = {t : ℝ | c i = 0} ∪ Set.Ioi u by rfl]
    exact (MeasurableSet.const _).union measurableSet_Ioi
  have he : noPrefix c T m u = ⋂ i ∈ range m, (fun ω => T ω i) ⁻¹' R i := by
    ext
    simp [noPrefix, R]
  rw [measureReal_def, he, h.clocks.measure_inter_preimage_eq_mul (range m) (fun i _ => hr i),
    ENNReal.toReal_prod, mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rcases (hc i).eq_or_lt with h0 | hp
  · simp [R, ← h0]
  · have he' : R i = Set.Ioi u := by ext; simp [R, hp.ne']
    rw [he']
    exact h.survival i hp _ hu

theorem conditional_gaussian (h : DriverLaw μ B T c) (hs : Summable (fun i => c i ^ 3))
    (hg : ∀ ω, controlled c T ω) {κ : ℝ} (hk : 0 < κ)
    (m : ℕ) (hu : 0 < u) (r : ℝ) :
    let Z := fun ω => jumpSum c T ω u - jumpPrefix c T m ω u
    μ.real (noPrefix c T m u ∩ {ω | Real.sqrt κ * B ω u + Z ω < -r}) =
      μ.real (noPrefix c T m u) * ∫ ω, normalTail ((r + Z ω)/Real.sqrt (κ*u)) ∂μ := by
  intro Z
  let S : Set ℕ := range m
  let X ω := branch S (T ω)
  let Y ω := -B ω u / Real.sqrt u
  let g z := (r+z) / Real.sqrt (κ*u)
  have hx : Measurable X := (branch_measurable S).comp h.measurableT
  have hy : Measurable Y := h.measurableB.eval.neg.div_const _
  have hz : Measurable Z := ((measurable_sum_at c u).comp h.measurableT).sub
    ((measurable_jumps (range m) c u).comp h.measurableT)
  have hgm : Measurable g := (measurable_const.add measurable_id).div_const _
  have hxz : IndepFun X Z μ := by
    change IndepFun X (fun ω => jumpSum c T ω u - jumpPrefix c T m ω u) μ
    rw [tail_eq hs hg m hu.le]
    exact (independent_branches h S).comp measurable_id (measurable_tail c m u)
  have hxy : IndepFun (fun ω => (X ω, Z ω)) Y μ :=
    h.independent.symm.comp
      (φ := fun (z : ℕ → ℝ) => (branch S z, jumpSum c id z u - jumpPrefix c id m z u))
      (ψ := fun (b : ℝ → ℝ) => -b u / Real.sqrt u)
      ((branch_measurable _).prodMk ((measurable_sum_at _ _).sub (measurable_jumps _ _ _)))
      ((measurable_pi_apply _).neg.div_const _)
  have hzy : IndepFun Z Y μ := hxy.comp measurable_snd measurable_id
  have hi := independent_pair hx hz hy hxz hxy
  let A := {p : ℝ × ℝ | g p.1 < p.2}
  have ha : MeasurableSet A := measurableSet_lt (hgm.comp measurable_fst) measurable_snd
  have he : {ω | Real.sqrt κ * B ω u + Z ω < -r} =
      (fun ω => (Z ω, Y ω)) ⁻¹' A := by
    ext ω
    change Real.sqrt κ * B ω u + Z ω < -r ↔ (r+Z ω) / Real.sqrt (κ*u) < -B ω u / Real.sqrt u
    rw [Real.sqrt_mul hk.le, div_mul_eq_div_div, div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hu),
      div_lt_iff₀ (Real.sqrt_pos.mpr hk)]
    constructor <;> intro hlt <;> linarith
  rw [he, no_prefix_eq, independent_measure hi (survived_measurable c m u) ha]
  exact congrArg (_ * ·) (split_normal hz hy hzy (standard_law h hu) hgm)

end Driver

end Entrance
