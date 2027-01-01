module

public import Entrance.Residual

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Passage

variable {Ω : Type} {B J : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {s t p₁ τ κ C : ℝ} {c : ℕ → ℝ}

def partialMass (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (m : ℕ) (ω : Ω) (u : ℝ) :=
  ∑ i ∈ range m, if T ω i ≤ u then c i else 0

private theorem prefix_decomposition (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (m : ℕ) (ω : Ω) (u : ℝ) :
    jumpPrefix c T m ω u + squareSum c m * u = partialMass c T m ω u := by
  rw [jumpPrefix, squareSum, sum_mul, ← sum_add_distrib, partialMass]
  apply sum_congr rfl
  intro i _
  split <;> ring

private theorem partial_inc (hc : ∀ i, 0 ≤ c i) {m l : ℕ} (hm : m ≤ l) (ω : Ω)
    {u v : ℝ} (hu : u ≤ v) : partialMass c T m ω u ≤ partialMass c T l ω v := by
  refine le_trans ?_ (show partialMass c T m ω v ≤ partialMass c T l ω v from
    sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i _ _ =>
      ite_nonneg (hc i) le_rfl)
  apply sum_le_sum
  intro i _
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' (h.trans hu))
  · exact hc i
  · exact le_rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem growing_mass (hc : ∀ i, 0 ≤ c i) (h : ProcessFacts μ B J T s t p₁ τ κ c)
    (hC : IsLUB (Set.range (squareSum c)) C) :
    (∀ m ω u, 0 ≤ u → partialMass c T m ω u ≤ J ω u + C*u) ∧
      ∀ ω u v, 0 ≤ u → u ≤ v → J ω u + C*u ≤ J ω v + C*v := by
  obtain ⟨φ, hφ, hJ⟩ := h.approximation
  have hm : Monotone (squareSum c) :=
    fun _ _ hmn => sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun _ _ _ => sq_nonneg _
  have hsq := (tendsto_atTop_isLUB hm hC).comp hφ.tendsto_atTop
  have hl : ∀ ω u, 0 ≤ u →
      Tendsto (fun i => partialMass c T (φ i) ω u) atTop (𝓝 (J ω u + C*u)) := by
    intro ω u hu
    exact ((hJ ω u hu).add (hsq.mul_const u)).congr fun _ => prefix_decomposition _ _ _ _ _
  constructor
  · intro m ω u hu
    apply ge_of_tendsto (hl ω u hu)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with i hi
    exact partial_inc hc hi ω le_rfl
  · intro ω u v hu huv
    exact le_of_tendsto_of_tendsto' (hl ω u hu) (hl ω v (hu.trans huv))
      (fun _ => partial_inc hc le_rfl ω huv)

private theorem tail_probability (hc : ∀ i, 0 ≤ c i) (h : ProcessFacts μ B J T s t p₁ τ κ c)
    (hC : IsLUB (Set.range (squareSum c)) C) {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) (m : ℕ) :
    Real.exp (-(u * ∑ i ∈ range m, c i)) - (C-squareSum c m)/ε ≤
      μ.real {ω | J ω u + C*u ≤ ε*u} := by
  let E := {ω | J ω u + C*u ≤ ε*u}
  let Z := fun ω => J ω u - jumpPrefix c T m ω u
  let R := fun ω => Z ω + (C-squareSum c m)*u
  have hR : 0 ≤ᵐ[μ] R := by
    refine Eventually.of_forall ?_
    intro ω
    have hm := (growing_mass hc h hC).1 m ω u hu.le
    rw [← prefix_decomposition] at hm
    change 0 ≤ J ω u - jumpPrefix c T m ω u + (C-squareSum c m)*u
    linarith
  obtain ⟨hZ, _, _, hmean, _⟩ := h.residual m u hu
  have hi : Integrable R μ := hZ.add (integrable_const _)
  have he : (∫ ω, R ω ∂μ) ≤ (C-squareSum c m)*u := by
    unfold R
    rw [integral_add hZ (integrable_const _), integral_const, probReal_univ, one_smul]
    exact add_le_of_nonpos_left hmean
  have hp : μ.real {ω | ε*u ≤ R ω} ≤ (C-squareSum c m)/ε := by
    apply le_of_mul_le_mul_left _ (mul_pos hε hu)
    refine (mul_meas_ge_le_integral_of_nonneg hR hi _).trans (he.trans (le_of_eq ?_))
    field_simp
  have hs : noPrefix c T m u ⊆ E ∪ {ω | ε*u ≤ R ω} := by
    intro ω hω
    by_cases hh : J ω u + C*u ≤ ε*u
    · exact Or.inl hh
    · right
      change ε*u ≤ J ω u - jumpPrefix c T m ω u + (C-squareSum c m)*u
      rw [prefix_absent hω]
      linarith
  rw [← h.avoidance m u hu]
  have hb := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  change μ.real (noPrefix c T m u) - (C-squareSum c m)/ε ≤ μ.real E
  linarith

omit [MeasurableSpace Ω] in
private theorem shift_id (B J : Ω → ℝ → ℝ) (τ C : ℝ) (ω : Ω) (u : ℝ) :
    height B J τ 1 ω u = basePath B (τ-C) ω u - (J ω u + C*u) := by
  unfold height basePath
  rw [Real.sqrt_one]
  ring

theorem shifted (hc : ∀ i, 0 ≤ c i) (h : ProcessFacts μ B J T s t p₁ τ 1 c)
    (hC : IsLUB (Set.range (squareSum c)) C) :
    ShiftFacts s τ C c (fun u => μ.real {ω | s < peak (height B J τ 1) u ω})
      (fun u => μ.real {ω | s ≤ peak (height B J τ 1) u ω}) := by
  obtain ⟨hl, hm⟩ := growing_mass hc h hC
  obtain ⟨hr, hh⟩ := h.reflection (τ-C)
  refine ⟨_, _, (fun ε u => μ.real {ω | J ω u + C*u ≤ ε*u}), hr, hh, ?_, ?_, ?_⟩
  · intro ε hε m
    filter_upwards [positiveTime] with u hu
    exact ⟨tail_probability hc h hC hε hu m, measureReal_le_one⟩
  · intro ε _
    filter_upwards [positiveTime] with u hu
    rw [← h.independent (τ-C) C ε u hu]
    refine measureReal_mono ?_
    rintro ω ⟨he, hh'⟩
    have hbase := peak_bound (H := basePath B (τ-C)) hu ω ((h.bounds u hu ω).2 _)
    obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := (lt_isLUB_iff hbase).mp hh'
    have hv : J ω w + C*w ≤ ε*u := (hm ω w u hw.1 hw.2).trans he
    have hgt : s < height B J τ 1 ω w := by rw [shift_id B J τ C]; linarith
    exact hgt.trans_le ((peak_bound (H := height B J τ 1) hu ω (h.bounds u hu ω).1).1
      ⟨w, hw, rfl⟩)
  · filter_upwards [positiveTime] with u hu
    refine measureReal_mono ?_
    intro ω he
    refine le_trans he ((peak_bound (H := height B J τ 1) hu ω (h.bounds u hu ω).1).2 ?_)
    rintro _ ⟨w, hw, rfl⟩
    have hv : 0 ≤ J ω w + C*w := by simpa [partialMass] using hl 0 ω w hw.1
    rw [shift_id B J τ C]
    exact (sub_le_self _ hv).trans
      ((peak_bound (H := basePath B (τ-C)) hu ω ((h.bounds u hu ω).2 _)).1 ⟨w, hw, rfl⟩)

omit [MeasurableSpace Ω] in
private theorem tube_late (hs : 0 < s) {d : ℝ} (hd : 0 < d)
    (hb : ∀ ω, IsLUB (basePath B t ω '' Set.Icc 0 1) (peak (basePath B t) 1 ω)) :
    ∃ r ε : ℝ, 0 < ε ∧ ({ω | T ω 0 ≤ 1/2} ∩ tube B t r ε) ⊆
      lateCrossing (basePath B t) (peak (basePath B t) 1) (fun ω => T ω 0) s d := by
  let ε := min (s/8) (d/8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεs : ε ≤ s/8 := min_le_left _ _
  have hεd : ε ≤ d/8 := min_le_right _ _
  have hr : 0 < s+2*ε := by positivity
  refine ⟨s+2*ε, ε, hε, ?_⟩
  rintro ω ⟨ht, hw⟩
  have hx := abs_lt.mp (hw 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨ht, ?_, ?_, ε, hε, ?_⟩
  · have hm : basePath B t ω 1 ≤ peak (basePath B t) 1 ω :=
      (hb ω).1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    linarith
  · refine lt_of_le_of_lt (b := s+3*ε) ((hb ω).2 ?_) (by linarith)
    rintro _ ⟨w, hww, rfl⟩
    linarith only [(abs_lt.mp (hw w hww)).2, mul_le_mul_of_nonneg_left hww.2 hr.le]
  · intro w hw'
    have hww : w ∈ Set.Icc (0:ℝ) 1 := ⟨hw'.1, hw'.2.trans (by norm_num)⟩
    linarith only [(abs_lt.mp (hw w hww)).2, mul_le_mul_of_nonneg_left hw'.2 hr.le, hεs, hε]

theorem support (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (h : ProcessFacts μ B J T s t p₁ τ 1 c)
    (hC : IsLUB (Set.range (squareSum c)) C) (ht : τ-C = t) :
    SupportFacts s (c 0) p₁ (μ.real {ω | s ≤ peak (height B J τ 1) 1 ω}) := by
  have hbase : ∀ ω, IsLUB (basePath B t ω '' Set.Icc 0 1) (peak (basePath B t) 1 ω) :=
    fun ω => peak_bound zero_lt_one ω ((h.bounds 1 zero_lt_one ω).2 t)
  refine ⟨Ω, inferInstance, μ, inferInstance, basePath B t, fun ω w => J ω w + C*w,
    peak (basePath B t) 1, peak (height B J τ 1) 1, fun ω => T ω 0, hbase, ?_, ?_, ?_,
    (h.measurable 1 zero_lt_one).1, h.reference, rfl⟩
  · intro ω w hw
    simpa [partialMass] using (growing_mass hc h hC).1 1 ω w hw.1
  · intro ω
    have he : (fun w => basePath B t ω w - (J ω w + C*w)) = height B J τ 1 ω := by
      funext w
      rw [shift_id B J τ C, ht]
    rw [he]
    exact peak_bound zero_lt_one ω (h.bounds 1 zero_lt_one ω).1
  · intro hd
    obtain ⟨r, ε, hε, hsub⟩ := tube_late (T := T) hs hd hbase
    obtain ⟨htube, he⟩ := h.support hd r ε hε
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
    rw [he]
    exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) htube

end Passage

end Entrance
