module

public import ReceiverTest.ScoreFrame
public import Mathlib.Probability.Independence.Integration

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {v w a b : ℝ}

/-- Directional moment data for the replacement step. -/
structure Moments (μ : Measure Ω) (X : Ω → ℝ) (v a : ℝ) : Prop where
  measurable : Measurable X
  memLp : MemLp X 4 μ
  mean : ∫ ω, X ω ∂μ = 0
  second : ∫ ω, (X ω)^2 ∂μ = v
  fourth : ∫ ω, (X ω)^4 ∂μ ≤ a

lemma Moments.int_pow [IsProbabilityMeasure μ] (h : Moments μ X v a) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ 4) :
    Integrable (fun ω => (X ω)^k) μ := by
  apply (integrable_norm_iff (h.memLp.aestronglyMeasurable.pow k)).mp
  have h' : MemLp X (↑k) μ := h.memLp.mono_exponent (by exact_mod_cast hk')
  simpa only [Pi.pow_apply, norm_pow] using h'.integrable_norm_pow hk.ne'

lemma Moments.mono (h : Moments μ X v a) (hab : a ≤ b) : Moments μ X v b :=
  { h with fourth := h.fourth.trans hab }

lemma integral_preserving {α : Type} [MeasurableSpace α] {ν : Measure α} {T : α → Ω}
    (h : MeasurePreserving T ν μ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (f : Ω → G)
    (hf : Measurable f) :
    (∫ x, f (T x) ∂ν) = ∫ y, f y ∂μ := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

lemma Moments.comp {α : Type} [MeasurableSpace α] {ν : Measure α} {T : α → Ω}
    (h : Moments μ X v a) (ht : MeasurePreserving T ν μ) :
    Moments ν (fun z => X (T z)) v a := by
  have hm := h.measurable
  refine ⟨hm.comp ht.measurable, h.memLp.comp_measurePreserving ht, ?_, ?_, ?_⟩
  · rw [integral_preserving ht X hm, h.mean]
  · rw [integral_preserving ht (fun z => (X z)^2) (by fun_prop), h.second]
  · rw [integral_preserving ht (fun z => (X z)^4) (by fun_prop)]
    exact h.fourth

variable [IsProbabilityMeasure μ]

private lemma power_product (h : IndepFun X Y μ) (hx : Moments μ X v a)
    (hy : Moments μ Y w b) {i j : ℕ} (hi : 0 < i) (hi' : i ≤ 4)
    (hj : 0 < j) (hj' : j ≤ 4) :
    Integrable (fun ω => (X ω)^i * (Y ω)^j) μ ∧
    (∫ ω, (X ω)^i * (Y ω)^j ∂μ) =
      (∫ ω, (X ω)^i ∂μ) * ∫ ω, (Y ω)^j ∂μ := by
  have hp : IndepFun (fun ω => (X ω)^i) (fun ω => (Y ω)^j) μ :=
    h.comp (φ := fun x => x^i) (ψ := fun y => y^j) (by fun_prop) (by fun_prop)
  have hf := hx.int_pow hi hi'
  have hg := hy.int_pow hj hj'
  exact ⟨hp.integrable_mul hf hg,
    hp.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

lemma Moments.add (hx : Moments μ X v a) (hy : Moments μ Y w b) (h : IndepFun X Y μ) :
    Moments μ (fun ω => X ω + Y ω) (v+w) (a+b+6*v*w) := by
  have hf := hx.memLp.integrable (by norm_num)
  have hg := hy.memLp.integrable (by norm_num)
  have hi := hx.int_pow (k := 2) (by decide) (by decide)
  have hj := hy.int_pow (k := 2) (by decide) (by decide)
  refine ⟨hx.measurable.add hy.measurable, hx.memLp.add hy.memLp, ?_, ?_, ?_⟩
  · rw [integral_add hf hg, hx.mean, hy.mean, zero_add]
  · have hp : Integrable (fun ω => X ω * Y ω) μ := h.integrable_mul hf hg
    simp only [show ∀ x y : ℝ, (x+y)^2 = x^2+y^2+2*(x*y) from fun x y => by ring]
    rw [integral_add (hi.fun_add hj) (hp.const_mul _), integral_add hi hj, integral_const_mul,
      h.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable,
      hx.mean, hx.second, hy.second]
    ring
  · obtain ⟨hi₁,h₁⟩ := power_product h hx hy (i := 3) (j := 1)
      (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hi₂,h₂⟩ := power_product h hx hy (i := 1) (j := 3)
      (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hi₃,h₃⟩ := power_product h hx hy (i := 2) (j := 2)
      (by decide) (by decide) (by decide) (by decide)
    have hf' := hx.int_pow (k := 4) (by decide) (by decide)
    have hg' := hy.int_pow (k := 4) (by decide) (by decide)
    have he (x y : ℝ) :
        (x+y)^4 = x^4+y^4 + (4*(x^3*y^1+x^1*y^3) + 6*(x^2*y^2)) := by ring
    simp only [he]
    rw [integral_add (hf'.fun_add hg') (((hi₁.fun_add hi₂).const_mul _).fun_add (hi₃.const_mul _)),
      integral_add hf' hg', integral_add ((hi₁.fun_add hi₂).const_mul _) (hi₃.const_mul _),
      integral_const_mul, integral_const_mul, integral_add hi₁ hi₂, h₁, h₂, h₃,
      hx.second, hy.second]
    simp only [pow_one, hx.mean, hy.mean, mul_zero, zero_mul, zero_add]
    linarith only [hx.fourth,hy.fourth]

lemma moments_sum {ι : Type} (S : Finset ι) {X : ι → Ω → ℝ} {v a : ι → ℝ}
    (hi : iIndepFun X μ) (h : ∀ i, Moments μ (X i) (v i) (a i)) :
    Moments μ (fun ω => ∑ i ∈ S, X i ω) (∑ i ∈ S, v i)
      (3*(∑ i ∈ S, v i)^2 + ∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact ⟨measurable_const, memLp_const _, by simp, by simp, by simp⟩
  | @insert i S hiS ih =>
    have hind : IndepFun (X i) (fun ω => ∑ j ∈ S, X j ω) μ := by
      simpa only [Finset.sum_fn] using
        (hi.indepFun_finsetSum_of_notMem (fun j => (h j).measurable) hiS).symm
    simp only [sum_insert hiS]
    apply ((h i).add ih hind).mono
    nlinarith only [sq_nonneg (v i)]

omit [IsProbabilityMeasure μ] in
lemma scalar_cauchy (hf : MemLp X 2 μ) (hg : MemLp Y 2 μ)
    (hf₀ : ∀ ω, 0 ≤ X ω) (hg₀ : ∀ ω, 0 ≤ Y ω) :
    (∫ ω, X ω * Y ω ∂μ) ≤
      Real.sqrt (∫ ω, (X ω)^2 ∂μ) * Real.sqrt (∫ ω, (Y ω)^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := X) (g := Y)
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall hf₀) (Eventually.of_forall hg₀) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

end Score
end ReceiverTest
