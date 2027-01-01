module

public import Entrance.Characteristic

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

open Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} {h τ b : ℝ}
  {A : GraphArray} {ρ : ℕ → ℕ}

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

def vector (n : ℕ) (h : ℝ) (x : ℝ → ℝ) : Coordinates n :=
  WithLp.toLp 2 fun j => difference x h j

theorem measurable_vector (n : ℕ) (h : ℝ) : Measurable (vector n h) := by
  have he : Measurable (fun x => fun j : Fin n => difference x h j) :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp he

def highest (v : Coordinates n) :=
  (range (n+1)).sup' (index_nonempty n) fun j => ∑ i : Fin n, if i.val < j then v i else 0

theorem highest_continuous (n : ℕ) : Continuous (highest (n := n)) := by
  refine Continuous.finset_sup'_apply (index_nonempty n) fun j _ => ?_
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases hi : i.val < j
  · simp only [hi, ↓reduceIte]
    exact PiLp.continuous_apply _ _ _
  · simp only [hi, ↓reduceIte]
    exact continuous_const

theorem highest_grid (n : ℕ) (h : ℝ) (x : ℝ → ℝ) (h₀ : x 0 = 0) :
    highest (vector n h x) = grid n h x := by
  have he (j : ℕ) (hj : j ∈ range (n+1)) :
      (∑ i : Fin n, if i.val < j then vector n h x i else 0) = x ((j:ℝ)*h) := by
    change (∑ i : Fin n, if i.val < j then difference x h i else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then difference x h i else 0),
      ← sum_filter]
    have hf : (range n).filter (· < j) = range j := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [hf]
    have ht (i : ℕ) : difference x h i =
        x ((↑(i+1):ℝ)*h) - x ((i:ℝ)*h) := by
      simp [difference, add_mul]
    simp_rw [ht, sum_range_sub (fun k : ℕ => x ((k:ℝ)*h))]
    simp [h₀]
  exact sup'_congr _ rfl he

omit [IsProbabilityMeasure μ] in
theorem vector_characteristic {X : Ω → ℝ → ℝ} (hm : Measurable X)
    (h : ℝ) (a : Coordinates n) :
    charFun (μ.map (vector n h ∘ X)) a = ∫ ω, wave a.ofLp h (X ω) ∂μ := by
  rw [charFun_apply, integral_map ((measurable_vector _ _).comp hm).aemeasurable
    (show AEStronglyMeasurable (fun x => Complex.exp (↑(inner ℝ x a)*Complex.I))
      (μ.map (vector n h ∘ X)) from
        (show Continuous (fun x => Complex.exp (↑(inner ℝ x a)*Complex.I)) by
          fun_prop).aestronglyMeasurable)]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simp [wave, PiLp.inner_apply, RCLike.inner_apply, vector, sum_mul]

theorem coordinate_starts (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) :
    ∀ᵐ ω ∂μ, ∀ i, c i = 0 ∨ 0 < T ω i := by
  refine ae_all_iff.mpr fun i => ?_
  rcases (hc i).eq_or_lt with hi | hi
  · exact Eventually.of_forall fun _ => Or.inl hi.symm
  have hp := H.survival i hi 0 le_rfl
  have hm : MeasurableSet {ω | 0 < T ω i} := measurableSet_lt measurable_const H.measurableT.eval
  have he : μ {ω | 0 < T ω i} = 1 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.one_ne_top]
    simpa [measureReal_def] using hp
  exact ((ae_iff_prob_eq_one (measurableSet_setOfPred.mp hm)).mpr he).mono fun _ hw => Or.inr hw

omit [MeasurableSpace Ω] in
theorem prefix_starts {ω : Ω} (hc : ∀ i, c i = 0 ∨ 0 < T ω i) (m : ℕ) :
    jumpPrefix c T m ω 0 = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rcases hc i with hi | hi
  · simp [hi]
  · simp [not_le.mpr hi]

theorem height_starts (H : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i)
    (τ κ : ℝ) :
    ∀ᵐ ω ∂μ, height B (jumpSum c T) τ κ ω 0 = 0 := by
  filter_upwards [coordinate_starts H hc, H.brownian.eval_zero_ae_eq_zero] with ω hω hb
  change B ω 0 = 0 at hb
  have hj : jumpSum c T ω 0 = 0 := by simp [jumpSum, prefix_starts hω]
  simp [height, hb, hj]

theorem row_starts (A : GraphArray) (n : ℕ) (H : DriverLaw μ B T c) :
    ∀ᵐ ω ∂product μ (weight A n), rowPath A B n ω 0 = 0 := by
  filter_upwards [coordinate_starts (driver_weight A n H) (weight_nonneg A n)] with ω hω
  simp [rowPath, height, prefix_starts hω]

def law (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ → ℝ) (hm : Measurable X)
    (n : ℕ) (h : ℝ) : ProbabilityMeasure (Coordinates n) :=
  ⟨μ.map (vector n h ∘ X), ⟨by
    rw [Measure.map_apply ((measurable_vector _ _).comp hm) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

theorem expectation {X : Ω → ℝ → ℝ} (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, X ω 0 = 0)
    (n : ℕ) (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z, f (highest z) ∂(law μ X hm n h : Measure (Coordinates n))) =
      ∫ ω, f (grid n h (X ω)) ∂μ := by
  change (∫ z, (f ∘ highest) z ∂μ.map (vector n h ∘ X)) = _
  rw [integral_map ((measurable_vector _ _).comp hm).aemeasurable
    (hf.comp (highest_continuous n)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hx] with ω hω
  exact congrArg f (highest_grid n h (X ω) hω)

theorem row_measurable (A : GraphArray) (n : ℕ) (H : DriverLaw μ B T c) :
    Measurable (rowPath A B n) :=
  prefix_path_measurable (driver_weight A n H) _ _ _

theorem law_tendsto (hp : Profile A.N A.x A.q ρ τ b c) (H : DriverLaw μ B T c)
    (hg : ∀ ω, controlled c T ω) (n : ℕ) (hh : 0 ≤ h) :
    Tendsto (fun k => law (product μ (weight A (ρ k))) (rowPath A B (ρ k))
      (row_measurable A (ρ k) H) n h) atTop
      (𝓝 (law μ (height B (jumpSum c T) τ (b-jumpCubic c))
        (sum_path_measurable H _ _) n h)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun a => ?_
  have he (i : ℕ) : charFun (law (product μ (weight A i)) (rowPath A B i)
      (row_measurable A i H) n h : Measure (Coordinates n)) a =
      expression a.ofLp h (linear A i) 0 (weight A i) (A.N i) := by
    rw [show (law (product μ (weight A i)) (rowPath A B i)
      (row_measurable A i H) n h : Measure (Coordinates n)) =
      (product μ (weight A i)).map (vector n h ∘ (rowPath A B i)) by rfl,
      vector_characteristic (row_measurable A i H)]
    exact prefix_characteristic (driver_weight A i H) (weight_nonneg A i) hh le_rfl _ _ _
  simp_rw [he]
  change Tendsto _ _ (𝓝 (charFun (μ.map (vector n h ∘
    height B (jumpSum c T) τ (b-jumpCubic c))) a))
  rw [vector_characteristic (sum_path_measurable H _ _)]
  exact factor_limit hp a.ofLp hh (limit_characteristic H hp.nonneg hp.summable hg hh
    (sub_nonneg.mpr hp.bound) _ _)

theorem grid_law (hp : Profile A.N A.x A.q ρ τ b c) (H : DriverLaw μ B T c)
    (hg : ∀ ω, controlled c T ω) (n : ℕ) (hh : 0 ≤ h)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ M, ∀ x y, dist (f x) (f y) ≤ M) :
    Tendsto (fun k => ∫ ω, f (grid n h (rowPath A B (ρ k) ω)) ∂product μ (weight A (ρ k)))
      atTop (𝓝 (∫ ω, f (grid n h (height B (jumpSum c T) τ (b-jumpCubic c) ω)) ∂μ)) := by
  obtain ⟨M, hM⟩ := hb
  let g : BoundedContinuousFunction (Coordinates n) ℝ :=
    ⟨⟨f ∘ highest, hf.comp (highest_continuous n)⟩, M, fun _ _ => hM _ _⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (law_tendsto hp H hg n hh) g
  have he (i : ℕ) : (∫ z, g z ∂(law (product μ (weight A i)) (rowPath A B i)
      (row_measurable A i H) n h : Measure (Coordinates n))) =
      ∫ ω, f (grid n h (rowPath A B i ω)) ∂product μ (weight A i) :=
    expectation (row_measurable A i H) (row_starts A i H) n h hf
  have he' : (∫ z, g z ∂(law μ (height B (jumpSum c T) τ (b-jumpCubic c))
      (sum_path_measurable H _ _) n h : Measure (Coordinates n))) =
      ∫ ω, f (grid n h (height B (jumpSum c T) τ (b-jumpCubic c) ω)) ∂μ :=
    expectation (sum_path_measurable H _ _) (height_starts H hp.nonneg _ _) n h hf
  simpa only [he, he'] using ht

end ProfileLaw

end Entrance
