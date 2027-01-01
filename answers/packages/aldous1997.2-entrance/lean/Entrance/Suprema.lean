module

public import Entrance.GridLaw

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

namespace ProfileLaw

open Driver

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u τ b : ℝ}
  {A : GraphArray} {ρ : ℕ → ℕ}

theorem test_bound {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x y, dist (f x) (f y) ≤ C) (x : ℝ) :
    ‖f x‖ ≤ C + ‖f 0‖ := by
  have h := hb x 0
  rw [dist_eq_norm] at h
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans h))

theorem test_error {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {f : ℝ → ℝ} {C δ : ℝ} {L : ℝ≥0} (hδ : 0 < δ) (hf : LipschitzWith L f)
    (hb : ∀ x y, dist (f x) (f y) ≤ C) :
    dist (∫ ω, f (X ω) ∂μ) (∫ ω, f (Y ω) ∂μ) ≤
      L*δ + C*μ.real {ω | δ < |X ω-Y ω|} := by
  have hI (Z : Ω → ℝ) (hZ : Measurable Z) : Integrable (fun ω => f (Z ω)) μ :=
    Integrable.of_bound (hf.continuous.measurable.comp hZ).aestronglyMeasurable _
      (Eventually.of_forall fun _ => test_bound hb _)
  let E := {ω | δ < |X ω-Y ω|}
  have he : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hx.sub hy))
  let G (ω : Ω) := (L:ℝ)*δ + E.indicator (fun _ => C) ω
  have hG : Integrable G μ := (integrable_const _).add ((integrable_const _).indicator he)
  have hi : Integrable (fun ω => |f (X ω) - f (Y ω)|) μ := ((hI X hx).sub (hI Y hy)).abs
  rw [Real.dist_eq, ← integral_sub (hI X hx) (hI Y hy)]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi hG ?_).trans ?_)
  · intro ω
    unfold G
    change |f (X ω) - f (Y ω)| ≤ _
    rw [← Real.dist_eq]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact (hb _ _).trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact hf.dist_le_mul_of_le (by rw [Real.dist_eq]; exact le_of_not_gt hω)
  · unfold G
    rw [integral_add (integrable_const _) ((integrable_const _).indicator he), integral_const,
      probReal_univ, one_smul, integral_indicator_const _ he, smul_eq_mul, mul_comm _ C]

theorem limit_grid (hp : Profile A.N A.x A.q ρ τ b c) (H : DriverLaw μ B T c)
    (hg : ∀ ω, controlled c T ω) (hu : 0 < u) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x y, dist (f x) (f y) ≤ C) :
    let X := height B (jumpSum c T) τ (b-jumpCubic c)
    Tendsto (fun k : ℕ => ∫ ω, f (grid (k^2) (mesh u k) (X ω)) ∂μ) atTop
      (𝓝 (∫ ω, f (peak X u ω) ∂μ)) := by
  intro X
  have hm : Measurable X := sum_path_measurable H _ _
  refine tendsto_integral_of_dominated_convergence (fun _ => C+‖f 0‖) (fun _ =>
    (hf.measurable.comp (ProfileLaw.measurable_grid _ _ (fun _ => hm.eval))).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => test_bound hb _) ?_
  exact Eventually.of_forall fun ω => (hf.tendsto _).comp
    (grid_tendsto hu (sum_upper H hp.nonneg hg _ _ _ ω) fun _ hw =>
      height_right H (hg ω) _ _ hw.1)

theorem row_parameters (hp : Profile A.N A.x A.q ρ τ b c) :
    ∃ M : ℝ, ∀ᶠ k in atTop, |linear A (ρ k)| ≤ M ∧ cubic A (ρ k) ≤ M := by
  let M := |τ|+|b|+1
  have ht : |τ| < M := by unfold M; linarith [abs_nonneg b]
  have hb : b < M := by unfold M; linarith [le_abs_self b, abs_nonneg τ]
  exact ⟨M, (hp.drift.abs.eventually (gt_mem_nhds ht)).and
    (hp.cubic.eventually (gt_mem_nhds hb)) |>.mono fun _ hk => ⟨hk.1.le, hk.2.le⟩⟩

theorem profile_tests (hp : Profile A.N A.x A.q ρ τ b c) (H : DriverLaw μ B T c)
    (hg : ∀ ω, controlled c T ω) (hu : 0 < u)
    {f : ℝ → ℝ} {C : ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hb : ∀ x y, dist (f x) (f y) ≤ C) :
    let X := height B (jumpSum c T) τ (b-jumpCubic c)
    Tendsto (fun k => ∫ ω, f (peak (rowPath A B (ρ k)) u ω) ∂product μ (weight A (ρ k)))
      atTop (𝓝 (∫ ω, f (peak X u ω) ∂μ)) := by
  intro X
  obtain ⟨M, hM⟩ := row_parameters hp
  have hC : 0 ≤ C := dist_nonneg.trans (hb 0 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/6/((L:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (L:ℝ)*δ ≤ ε/6 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hsmall : Tendsto (fun l => C*meshCost u M δ l) atTop (𝓝 0) := by
    simpa using (cost_tendsto u M hδ).const_mul C
  have ht := limit_grid hp H hg hu hf.continuous hb
  obtain ⟨l, hl, hl₁, hl₂⟩ := ((eventually_gt_atTop 0).and
    ((hsmall.eventually (gt_mem_nhds (show 0 < ε/6 by positivity))).and
      (Metric.tendsto_nhds.mp ht (ε/3) (by positivity)))).exists
  have hw := grid_law hp H hg (l^2) (mesh_pos hu hl).le hf.continuous ⟨C,hb⟩
  filter_upwards [hM, Metric.tendsto_nhds.mp hw (ε/3) (by positivity)] with k hk hk'
  have hrow : Measurable (peak (rowPath A B (ρ k)) u) := prefix_measurable
    (driver_weight A _ H) (weight_nonneg A _) hu.le _ _ _
  have hgrid : Measurable (fun ω => grid (l^2) (mesh u l) (rowPath A B (ρ k) ω)) :=
    ProfileLaw.measurable_grid _ _ (fun _ => (row_measurable A _ H).eval)
  have h₁ := (test_error (μ := product μ (weight A (ρ k))) hrow hgrid hδ hf hb).trans
    (add_le_add hδ' (mul_le_mul_of_nonneg_left (row_grid_error A _ H hu hk.1 hk.2 δ hl) hC))
  have hd := h₁.trans_lt (show ε/6+C*meshCost u M δ l < ε/3 by linarith)
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hd
    ((dist_triangle _ _ _).trans_lt (add_lt_add hk' hl₂))) |>.trans_le (by linarith)

theorem weak_lipschitz {M : ℕ → Measure ℝ} {L : Measure ℝ}
    (hM : ∀ k, IsProbabilityMeasure (M k)) (hL : IsProbabilityMeasure L)
    (h : ∀ f : ℝ → ℝ, (∃ C, ∀ x y, dist (f x) (f y) ≤ C) → (∃ K, LipschitzWith K f) →
      Tendsto (fun k => ∫ x, f x ∂M k) atTop (𝓝 (∫ x, f x ∂L))) : WeakReal M L := by
  let P k : ProbabilityMeasure ℝ := ⟨M k, hM k⟩
  let Q : ProbabilityMeasure ℝ := ⟨L,hL⟩
  have ht : Tendsto P atTop (𝓝 Q) := tendsto_iff_forall_lipschitz_integral_tendsto.mpr h
  intro f hf hbound
  obtain ⟨C,hC⟩ := hbound
  let g : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨f,hf⟩, C+C, fun x y => by
      change dist (f x) (f y) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (hC x) (hC y))⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g

theorem profile_law (hp : Profile A.N A.x A.q ρ τ b c) (H : DriverLaw μ B T c)
    (hg : ∀ ω, controlled c T ω) (hu : 0 < u) :
    WeakReal (fun k => A.supremumLaw (ρ k) u)
      (μ.map (peak (height B (jumpSum c T) τ (b-jumpCubic c)) u)) := by
  have hm := sum_peak_measurable H hp.nonneg hg τ (b-jumpCubic c) hu.le
  refine weak_lipschitz (fun k => (supremumCDF A (ρ k) 1 u one_pos hu).1) (map_prob hm) ?_
  rintro f ⟨C,hC⟩ ⟨L,hf⟩
  have he (i : ℕ) : (∫ x, f x ∂A.supremumLaw i u) =
      ∫ ω, f (peak (rowPath A B i) u ω) ∂product μ (weight A i) := by
    rw [row_map A i H hu.le]
    exact integral_map (prefix_measurable (driver_weight A _ H) (weight_nonneg _ _)
      hu.le _ _ _).aemeasurable hf.continuous.aestronglyMeasurable
  simp_rw [he, integral_map hm.aemeasurable hf.continuous.aestronglyMeasurable]
  exact profile_tests hp H hg hu hf hC

end ProfileLaw

/-- The limiting driver governs the running supremum of each convergent profile.
See `thm:profile-supremum`. -/
theorem profileSupremum (A : GraphArray) (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ)
    (hp : Profile A.N A.x A.q ρ τ b c) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (h : DriverLaw μ B T c)
    (u : ℝ) (hu : 0 < u) :
    WeakReal (fun k => A.supremumLaw (ρ k) u)
      (μ.map (peak (height B (jumpSum c T) τ (b-jumpCubic c)) u)) := by
  obtain ⟨S, he, hS, hg⟩ := Driver.version h hp.nonneg hp.summable
  have heq : peak (height B (jumpSum c S) τ (b-jumpCubic c)) u =ᵐ[μ]
      peak (height B (jumpSum c T) τ (b-jumpCubic c)) u := by
    filter_upwards [he] with ω hω
    have hpath : height B (jumpSum c S) τ (b-jumpCubic c) ω =
        height B (jumpSum c T) τ (b-jumpCubic c) ω := by
      funext w
      simp only [height, jumpSum, jumpPrefix, hω]
    rw [peak, peak, hpath]
  rw [← Measure.map_congr heq]
  exact ProfileLaw.profile_law hp hS hg hu

end Entrance
