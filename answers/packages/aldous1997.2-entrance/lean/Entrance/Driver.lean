module

public import Entrance.Conditioning

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ}

def gridAbove (F : (ℝ → ℝ) → ℝ → ℝ) (z u : ℝ) :=
  {b | ∃ q, z < F b (sample u q)}

theorem measurable_grid (F : (ℝ → ℝ) → ℝ → ℝ) (hf : ∀ w, Measurable (fun b => F b w))
    (z u : ℝ) : MeasurableSet (gridAbove F z u) := by
  rw [gridAbove, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (hf _)

omit [IsProbabilityMeasure μ] in
theorem bounded_base (h : DriverLaw μ B T c) (ω : Ω) (a u : ℝ) :
    BddAbove (basePath B a ω '' Set.Icc 0 u) := by
  apply isCompact_Icc.bddAbove_image
  have := h.continuousB ω
  unfold basePath
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem independent_base (h : DriverLaw μ B T c) (a C ε s : ℝ) {u : ℝ} (hu : 0 < u) :
    let E := {ω | jumpSum c T ω u + C*u ≤ ε*u}
    let H := {ω | s + ε*u < peak (basePath B a) u ω}
    μ.real (E ∩ H) = μ.real E * μ.real H := by
  intro E H
  have he : E = T ⁻¹' {z | jumpSum c id z u + C*u ≤ ε*u} := rfl
  have hh : H = B ⁻¹' gridAbove (basePath id a) (s+ε*u) u := by
    unfold H
    rw [peak_event hu.le (fun ω => bounded_base h ω a u)]
    ext ω
    refine crosses_iff hu.le ?_
    intro w _
    have := h.continuousB ω
    unfold basePath
    fun_prop
  rw [he, hh]
  refine independent_measure h.independent.symm
    (measurableSet_le ((measurable_sum_at _ _).add measurable_const) measurable_const)
    (measurable_grid _ ?_ _ _)
  intro w
  unfold basePath
  fun_prop

def offset (a r : ℝ) (b : ℝ → ℝ) (w : ℝ) := |basePath id a b w - r*w|

def inside (a r ε : ℝ) :=
  {b : ℝ → ℝ | ∃ d : ℚ, (d:ℝ) < ε ∧ b ∉ gridAbove (offset a r) d 1}

theorem measurable_inside (a r ε : ℝ) : MeasurableSet (inside a r ε) := by
  rw [inside, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro d
  rw [Set.ofPred_and]
  refine (MeasurableSet.const _).inter (measurable_grid _ ?_ _ _).compl
  intro w
  unfold offset basePath
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem inside_eq (h : DriverLaw μ B T c) (a r ε : ℝ) :
    tube B a r ε = B ⁻¹' inside a r ε := by
  ext ω
  have hf : Continuous (offset a r (B ω)) := by
    unfold offset basePath
    have := h.continuousB ω
    fun_prop
  constructor
  · intro hω
    obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr zero_le_one) hf.continuousOn
    obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (hω v hv)
    refine ⟨d, hd', ?_⟩
    rintro ⟨q, hq⟩
    exact (not_lt.mpr (le_trans (hm (sample_mem zero_le_one q)) hd.le)) hq
  · rintro ⟨d, hd, hbad⟩ w hw
    refine lt_of_le_of_lt (le_of_not_gt ?_) hd
    intro hgt
    exact hbad ((crosses_iff (X := offset a r) (ω := B ω) (z := d) zero_le_one
      (fun _ _ => hf.continuousWithinAt)).mp ⟨w, hw, hgt⟩)

theorem support_split (h : DriverLaw μ B T c) (hc : 0 < c 0) (t r ε : ℝ) :
    μ.real ({ω | T ω 0 ≤ 1/2} ∩ tube B t r ε) =
      (1-Real.exp (-(c 0/2))) * μ.real (tube B t r ε) := by
  have he : {ω | T ω 0 ≤ 1/2} = T ⁻¹' {z | z 0 ≤ 1/2} := rfl
  rw [he, inside_eq h, independent_measure h.independent.symm
    (measurableSet_le (measurable_pi_apply _) measurable_const) (measurable_inside _ _ _), ← he]
  have hcomp : {ω | T ω 0 ≤ 1/2} = {ω | 1/2 < T ω 0}ᶜ := by ext; simp
  rw [hcomp, measureReal_compl (measurableSet_lt measurable_const h.measurableT.eval),
    probReal_univ, h.survival 0 hc _ (by norm_num)]
  ring_nf

end Driver

/-- The Brownian and clock law gives the path comparisons on a version of the clocks.
See `lem:driver-paths`. -/
theorem driverPaths (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hsum : Summable (fun i => c i ^ 3))
    (s t p₁ τ κ : ℝ) (hk : 0 ≤ κ) (hw : WienerCrossings μ B s t p₁) :
    ∃ T' : Ω → ℕ → ℝ, T' =ᵐ[μ] T ∧ ProcessFacts μ B (jumpSum c T') T' s t p₁ τ κ c := by
  obtain ⟨S, he, hh, hg⟩ := Driver.version h hc hsum
  refine ⟨S, he, ?_⟩
  exact {
    bounds := fun u _ ω =>
      ⟨Driver.sum_upper hh hc hg τ κ u ω, fun a => Driver.bounded_base hh ω a u⟩
    measurable := fun _ hu =>
      ⟨Driver.sum_peak_measurable hh hc hg τ κ hu.le,
       fun m => Driver.prefix_measurable hh hc hu.le m τ κ⟩
    approximation := ⟨jumpCut c, Driver.cut_strict hsum, fun ω _ hu =>
      Driver.cut_limit (hg ω) hu⟩
    prefixes := fun _ hu => Driver.prefix_weak hh hc hsum hg τ κ hu.le
    maximal := fun u hu m θ hθ δ hδ => prefixMaximum Ω μ B S c hh hc s τ κ u hk hu m θ δ hθ hδ
    residual := fun m _ hu => Driver.tail_moments hh hc hsum hg m hu.le
    avoidance := fun m _ hu => Driver.no_prefix_prob hh hc m hu.le
    gaussian := fun hk' m _ hu r => Driver.conditional_gaussian hh hsum hg hk' m hu r
    reflection := hw.reflection
    independent := fun a C ε _ hu => Driver.independent_base hh a C ε s hu
    reference := hw.reference
    support := fun h₀ r ε hε => ⟨hw.support r ε hε, Driver.support_split hh h₀ t r ε⟩ }

theorem driver_profiles {A : GraphArray} {s t p₁ : ℝ} (h : DriverLimits A s t p₁) :
    ProfileLimits A s t p₁ := by
  intro ρ τ b c hr hq hp
  obtain ⟨Ω, mΩ, μ, hμ, B, T, hd, hw, hlim⟩ := h ρ τ b c hr hq hp
  obtain ⟨S, he, hh⟩ := driverPaths Ω μ B T c hd hp.nonneg hp.summable s t p₁ τ _
    (sub_nonneg.mpr hp.bound) hw
  refine ⟨Ω, mΩ, μ, hμ, B, jumpSum c S, S, hh, ?_⟩
  intro u hu
  have heq : peak (height B (jumpSum c S) τ (b-jumpCubic c)) u =ᵐ[μ]
      peak (height B (jumpSum c T) τ (b-jumpCubic c)) u := by
    filter_upwards [he] with ω hω
    have hpath : height B (jumpSum c S) τ (b-jumpCubic c) ω =
        height B (jumpSum c T) τ (b-jumpCubic c) ω := by
      funext w
      simp only [height, jumpSum, jumpPrefix, hω]
    rw [peak, peak, hpath]
  rw [Measure.map_congr heq]
  exact hlim u hu

/-- The law at one marking intensity determines the input scaling under driver convergence.
See `thm:driver-mark`. -/
theorem driverMarkConverse (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (h : DriverLimits A s t (p 1))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact singleMarkConverse A s t p hs hp (driver_profiles h) hobs

/-- A common weak component mass limit determines the input scaling under driver convergence.
See `thm:driver-component`. -/
theorem driverComponentConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (h : DriverLimits A s t (p 1)) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hr : ReferenceSuprema B s p) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact componentConverse A B μ s t p hs hp (driver_profiles h) hA hB hr

end Entrance
