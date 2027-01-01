module

public import Entrance.ForwardBase
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {F : (Fin m → ℝ) → ℝ} {C : ℝ} {L : ℝ≥0}

/-- Convergence via approximants with a scalar error that has an iterated limit zero. -/
theorem by_approximation {f g : ℕ → ℝ} {A E : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {z : ℝ}
    (ha : ∀ k, Tendsto (A k) atTop (𝓝 (g k)))
    (he : ∀ k, Tendsto (E k) atTop (𝓝 (e k)))
    (hd : ∀ k n, dist (f n) (A k n) ≤ E k n)
    (hg : Tendsto g atTop (𝓝 z)) (hz : Tendsto e atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : 0 < ε/4 := by positivity
  obtain ⟨k,hk₁,hk₂⟩ := ((Metric.tendsto_nhds.mp hg _ h).and
    (hz.eventually (gt_mem_nhds h))).exists
  filter_upwards [Metric.tendsto_nhds.mp (ha k) _ h,
    (he k).eventually (gt_mem_nhds (show e k < ε/2 by linarith))] with n hn₁ hn₂
  exact (dist_triangle4 _ (A k n) (g k) _).trans_lt (by linarith [hd k n])

theorem test_size (hC : ∀ x y, dist (F x) (F y) ≤ C) (x) :
    ‖F x‖ ≤ C + ‖F 0‖ := by
  have h := hC x 0
  rw [dist_eq_norm] at h
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans h)

theorem test_int {X : Ω → Fin m → ℝ} (hx : Measurable X)
    (hf : Continuous F) (hC : ∀ x y, dist (F x) (F y) ≤ C) :
    Integrable (fun ω => F (X ω)) μ :=
  Integrable.of_bound (hf.measurable.comp hx).aestronglyMeasurable _
    (Eventually.of_forall fun _ => test_size hC _)

theorem order_cost {X Y : Ω → Fin m → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hxi : ∀ i, Integrable (fun ω => X ω i) μ)
    (hyi : ∀ i, Integrable (fun ω => Y ω i) μ)
    (ho : ∀ᵐ ω ∂μ, ∀ i, X ω i ≤ Y ω i)
    (hf : LipschitzWith L F) (hC : ∀ x y, dist (F x) (F y) ≤ C) :
    dist (∫ ω, F (X ω) ∂μ) (∫ ω, F (Y ω) ∂μ) ≤
      L * ∑ i, ((∫ ω, Y ω i ∂μ) - ∫ ω, X ω i ∂μ) := by
  have hx' := test_int (μ := μ) hx hf.continuous hC
  have hy' := test_int (μ := μ) hy hf.continuous hC
  let D (i : Fin m) (ω : Ω) := Y ω i - X ω i
  have hi : ∀ i, Integrable (D i) μ := fun i => (hyi i).sub (hxi i)
  have hj : Integrable (fun ω => (L:ℝ) * ∑ i, D i ω) μ :=
    (integrable_finsetSum univ (fun i _ => hi i)).const_mul _
  rw [Real.dist_eq, ← integral_sub hx' hy']
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hx'.sub hy').abs hj ?_).trans_eq ?_)
  · filter_upwards [ho] with ω hω
    have hn : ∀ i, 0 ≤ D i ω := fun i => sub_nonneg.mpr (hω i)
    change |F (X ω) - F (Y ω)| ≤ _
    rw [← Real.dist_eq]
    apply hf.dist_le_mul_of_le
    refine (dist_pi_le_iff (sum_nonneg fun i _ => hn i)).mpr fun i => ?_
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (hn i)]
    exact single_le_sum (f := fun j => D j ω) (fun j _ => hn j) (mem_univ i)
  · rw [integral_const_mul, integral_finsetSum univ (fun i _ => hi i)]
    exact congrArg ((L:ℝ) * ·) (sum_congr rfl fun i _ => integral_sub (hyi i) (hxi i))

theorem exceptional_cost {X Y : Ω → Fin m → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hf : LipschitzWith L F) (hC : ∀ x y, dist (F x) (F y) ≤ C)
    {δ : ℝ} (hδ : 0 ≤ δ) (E : Set Ω) (he : MeasurableSet E)
    (ho : ∀ ω ∉ E, dist (X ω) (Y ω) ≤ δ) :
    dist (∫ ω, F (X ω) ∂μ) (∫ ω, F (Y ω) ∂μ) ≤ L*δ + C * μ.real E := by
  have hx' := test_int (μ := μ) hx hf.continuous hC
  have hy' := test_int (μ := μ) hy hf.continuous hC
  let G (ω : Ω) := (L:ℝ)*δ + E.indicator (fun _ => C) ω
  have hG : Integrable G μ := (integrable_const _).add ((integrable_const _).indicator he)
  rw [Real.dist_eq, ← integral_sub hx' hy']
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (hx'.sub hy').abs hG ?_).trans_eq ?_)
  · intro ω
    unfold G
    change |F (X ω) - F (Y ω)| ≤ _
    rw [← Real.dist_eq]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact (hC _ _).trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact hf.dist_le_mul_of_le (ho ω hω)
  · unfold G
    rw [integral_add (integrable_const _) ((integrable_const _).indicator he), integral_const,
      probReal_univ, one_smul, integral_indicator_const _ he, smul_eq_mul, mul_comm _ C]

variable {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {P : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, S n → Fin m → ℝ} {Y : Ω → Fin m → ℝ}

def tests (P : ∀ n, Measure (S n)) (X : ∀ n, S n → Fin m → ℝ)
    (μ : Measure Ω) (Y : Ω → Fin m → ℝ) :=
  ∀ (f : (Fin m → ℝ) → ℝ) (C : ℝ) (L : ℝ≥0), LipschitzWith L f →
    (∀ x y, dist (f x) (f y) ≤ C) →
      Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ ω, f (Y ω) ∂μ))

theorem tests_continuous (hx : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (h : tests P X μ Y) (hf : Continuous F) (hb : ∃ C, ∀ x, |F x| ≤ C) :
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P n) atTop (𝓝 (∫ ω, F (Y ω) ∂μ)) := by
  let M (n : ℕ) : ProbabilityMeasure (Fin m → ℝ) :=
    ⟨(P n).map (X n),⟨by rw [Measure.map_apply (hx n) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩
  let N : ProbabilityMeasure (Fin m → ℝ) :=
    ⟨μ.map Y,⟨by rw [Measure.map_apply hy MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩⟩
  have ht : Tendsto M atTop (𝓝 N) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f ⟨C,hC⟩ ⟨L,hf'⟩
    change Tendsto (fun n => ∫ x, f x ∂(P n).map (X n)) _ (𝓝 (∫ x, f x ∂μ.map Y))
    simp_rw [integral_map (hx _).aemeasurable hf'.continuous.aestronglyMeasurable,
      integral_map hy.aemeasurable hf'.continuous.aestronglyMeasurable]
    exact h f C L hf' hC
  obtain ⟨C,hC⟩ := hb
  let f : BoundedContinuousFunction (Fin m → ℝ) ℝ :=
    ⟨⟨F,hf⟩,C+C,fun x y => by
      change dist (F x) (F y) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (hC x) (hC y))⟩
  have h' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  change Tendsto (fun n => ∫ x, F x ∂(P n).map (X n)) _ (𝓝 (∫ x, F x ∂μ.map Y)) at h'
  simp_rw [integral_map (hx _).aemeasurable hf.aestronglyMeasurable,
    integral_map hy.aemeasurable hf.aestronglyMeasurable] at h'
  exact h'

theorem sandwich (hx : ∀ n, Measurable (X n))
    (hxi : ∀ n i, Integrable (fun ω => X n ω i) (P n))
    (hmean : ∀ i, Tendsto (fun n => ∫ ω, X n ω i ∂P n) atTop (𝓝 (∫ ω, Y ω i ∂μ)))
    (U : ℕ → ∀ n, S n → Fin m → ℝ) (V : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ k n, Measurable (U k n)) (hv : ∀ k, Measurable (V k))
    (hui : ∀ k n i, Integrable (fun ω => U k n ω i) (P n))
    {R : ℝ} (hb : ∀ k ω i, |V k ω i| ≤ R)
    (ho : ∀ k n, ∀ᵐ ω ∂P n, ∀ i, X n ω i ≤ U k n ω i)
    (ht : ∀ k, tests P (U k) μ (V k))
    (ht' : ∀ k i, Tendsto (fun n => ∫ ω, U k n ω i ∂P n) atTop (𝓝 (∫ ω, V k ω i ∂μ)))
    (hg : ∀ᵐ ω ∂μ, Tendsto (fun k => V k ω) atTop (𝓝 (Y ω))) :
    tests P X μ Y := by
  intro f C L hf hC
  have h₁ : Tendsto (fun k => ∫ ω, f (V k ω) ∂μ) atTop (𝓝 (∫ ω, f (Y ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C+‖f 0‖)
      (fun k => (hf.continuous.measurable.comp (hv k)).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => test_size hC _)
      (hg.mono fun _ hω => (hf.continuous.tendsto _).comp hω)
  have h₂ (i : Fin m) : Tendsto (fun k => ∫ ω, V k ω i ∂μ) atTop (𝓝 (∫ ω, Y ω i ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun k => (hv k).eval.aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb k ω i)
      (hg.mono fun _ hω => tendsto_pi_nhds.mp hω i)
  let cost (k : ℕ) (n : ℕ) :=
    (L:ℝ) * ∑ i, ((∫ ω, U k n ω i ∂P n) - ∫ ω, X n ω i ∂P n)
  let err (k : ℕ) := (L:ℝ) * ∑ i, ((∫ ω, V k ω i ∂μ) - ∫ ω, Y ω i ∂μ)
  refine by_approximation (E := cost) (e := err)
    (fun k => ht k f C L hf hC) ?_ ?_ h₁ ?_
  · exact fun k => (tendsto_finsetSum univ (fun i _ =>
      (ht' k i).sub (hmean i))).const_mul (L:ℝ)
  · exact fun k n => order_cost (hx n) (hu k n) (hxi n) (hui k n) (ho k n) hf hC
  · have h₃ (i : Fin m) :
        Tendsto (fun k => (∫ ω, V k ω i ∂μ) - ∫ ω, Y ω i ∂μ) atTop (𝓝 0) := by
      simpa using (h₂ i).sub_const (∫ ω, Y ω i ∂μ)
    simpa [err] using (tendsto_finsetSum univ (fun i _ => h₃ i)).const_mul (L:ℝ)

end Inverse

end Forward
end Entrance
