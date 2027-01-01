module

public import ReceiverTest.ScoreBlocks
public import ReceiverTest.NormalMoments

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ}

abbrev normalProduct (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => gaussianReal 0 1

private lemma standard_moments : Moments (gaussianReal 0 1) id 1 3 := by
  have h₂ : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa [integral_id_gaussianReal] using h
  have hi₂ : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hi₄ : Integrable (fun x : ℝ => x^4) (gaussianReal 0 1) := by
    apply (integrable_norm_iff (by fun_prop)).mp
    have h : MemLp id (↑(4 : ℕ)) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    simpa only [id_eq, norm_pow] using h.integrable_norm_pow (by decide)
  refine ⟨measurable_id, memLp_id_gaussianReal' _ (by simp), integral_id_gaussianReal, h₂, ?_⟩
  have h := square_moments.2
  have he (x : ℝ) : (standardizedSquare ^ 2) x = (x^4 - 2*x^2 + 1)/2 := by
    rw [Pi.pow_apply, standardizedSquare, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp only [he] at h
  rw [integral_div, integral_add (hi₄.sub' (hi₂.const_mul _)) (integrable_const _),
    integral_sub hi₄ (hi₂.const_mul _), integral_const_mul, h₂, integral_const] at h
  norm_num at h
  simp only [id_eq]
  linarith

private lemma moments_map_iff {X : Ω → ℝ} (hm : Measurable X) {v a : ℝ} :
    Moments (μ.map X) id v a ↔ Moments μ X v a := by
  constructor
  · intro h
    exact h.comp (show MeasurePreserving X μ (μ.map X) from ⟨hm,rfl⟩)
  · intro h
    refine ⟨measurable_id, (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).mpr h.memLp,
      ?_, ?_, ?_⟩
    · rw [integral_map hm.aemeasurable (by fun_prop)]; exact h.mean
    · rw [integral_map hm.aemeasurable (by fun_prop)]; exact h.second
    · rw [integral_map hm.aemeasurable (by fun_prop)]; exact h.fourth

lemma normal_moments_of_char [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X)
    (v : ℝ) (hv : 0 ≤ v)
    (h : ∀ t, charFun (μ.map X) t = Complex.exp (-(v:ℂ)*(t:ℂ)^2/2)) :
    Moments μ X v (3*v^2) := by
  have he : μ.map X = (gaussianReal 0 1).map (fun y => Real.sqrt v * y) := by
    apply Measure.ext_of_charFun
    ext1 t
    rw [h, charFun_map_mul, charFun_gaussianReal]
    simp only [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hv]
    norm_num
    congr 1
    ring
  rw [← moments_map_iff hm, he, moments_map_iff (by fun_prop)]
  have hx := standard_moments
  refine ⟨by fun_prop, hx.memLp.const_mul _, ?_, ?_, ?_⟩
  · rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  · simp only [mul_pow, integral_const_mul, Real.sq_sqrt hv]
    simpa using congrArg (v * ·) hx.second
  · have hh := mul_le_mul_of_nonneg_left hx.fourth (sq_nonneg v)
    have hp : (Real.sqrt v)^4 = v^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt hv]
    simp only [mul_pow, hp, integral_const_mul]
    simpa [mul_comm] using hh

lemma char_direction {Y : Ω → Vec k} (hm : Measurable Y) (w : Vec k) :
    charFun (μ.map Y) w = charFun (μ.map (fun z => ⟪Y z,w⟫)) 1 := by
  rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp

lemma char_linear (a : ι → ℝ) (t : ℝ) :
    charFun ((normalProduct ι).map (fun z => ∑ i, a i*z i)) t =
      Complex.exp (-((∑ i, (a i)^2 : ℝ):ℂ)*(t:ℂ)^2/2) := by
  have hi : iIndepFun (fun i (z : ι → ℝ) => a i*z i) (normalProduct ι) :=
    iIndepFun_pi (X := fun i z => a i*z) (by fun_prop)
  have he (i) :
      charFun ((normalProduct ι).map (fun z => a i*z i)) t =
        Complex.exp (-(a i:ℂ)^2*(t:ℂ)^2/2) := by
    have hm := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
    change charFun ((normalProduct ι).map (fun z => a i * Function.eval i z)) t = _
    rw [charFun_map_mul_comp hm.measurable.aemeasurable, hm.map_eq, charFun_gaussianReal]
    norm_num
    congr 1
    ring
  rw [hi.charFun_map_fun_sum_eq_prod (fun i => Measurable.aemeasurable (by fun_prop)),
    Finset.prod_apply, Complex.ofReal_sum,
    ← sum_neg_distrib, sum_mul, sum_div, Complex.exp_sum]
  exact prod_congr rfl fun i _ => by simpa using he i

/-- Gaussian replacement of a categorical draw with matched covariance. -/
def normalBlock (p : State → ℝ) (V : State → Vec k) (z : State → ℝ) :=
  ∑ s, (Real.sqrt (p s) * z s) • V s

lemma measurable_normalBlock (p : State → ℝ) (V : State → Vec k) :
    Measurable (normalBlock p V) := by
  unfold normalBlock
  fun_prop

variable {p : ι → State → ℝ} {V : ι → State → Vec k} {d L : ℝ}

lemma normalBlock_char (h : Frame p V d L) (i : ι) (w : Vec k) (t : ℝ) :
    charFun ((normalProduct State).map (fun z => ⟪normalBlock (p i) (V i) z,w⟫)) t =
      Complex.exp (-(varAt (p i) (V i) w:ℂ)*(t:ℂ)^2/2) := by
  let a := fun s => Real.sqrt (p i s) * ⟪V i s,w⟫
  have he : (fun z => ⟪normalBlock (p i) (V i) z,w⟫) =
      fun z => ∑ s, a s * z s := by
    ext z
    rw [normalBlock, sum_inner]
    refine sum_congr rfl fun s _ => ?_
    rw [real_inner_smul_left]
    unfold a
    ring
  have ha : ∑ s, (a s)^2 = varAt (p i) (V i) w := by
    refine sum_congr rfl fun s _ => ?_
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (h.nonneg i s)]
  rw [he, char_linear, ha]

lemma normalBlock_law (h : Frame p V d L) (i : ι) :
    Block (normalProduct State) (normalBlock (p i) (V i)) (p i) (V i) := by
  have hm := measurable_normalBlock (p i) (V i)
  exact gaussian_block h i hm fun w =>
    normal_moments_of_char (by fun_prop) _ (varAt_nonneg h i w) (normalBlock_char h i w)

lemma normalBlock_vec_char (h : Frame p V d L) (i : ι) (w : Vec k) :
    charFun ((normalProduct State).map (normalBlock (p i) (V i))) w =
      Complex.exp (-(varAt (p i) (V i) w:ℂ)/2) := by
  rw [char_direction (measurable_normalBlock _ _), normalBlock_char h]
  simp

def vectorize (z : Fin k → ℝ) : Vec k := WithLp.toLp 2 z

lemma measurable_vectorize : Measurable (vectorize (k := k)) := by
  unfold vectorize
  fun_prop

lemma vectorize_char (w : Vec k) :
    charFun ((normalProduct (Fin k)).map vectorize) w = Complex.exp (-((‖w‖:ℂ)^2)/2) := by
  rw [char_direction measurable_vectorize]
  have he : (fun z => ⟪vectorize z,w⟫) = fun z => ∑ i, w i * z i := by
    ext z
    rw [PiLp.inner_apply]
    simp [vectorize]
  rw [he, char_linear]
  have hn : ∑ i, (w i)^2 = ‖w‖^2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  rw [hn]
  simp

lemma vec_chiLaw (k : ℕ) :
    ((normalProduct (Fin k)).map vectorize).map (fun z => ‖z‖^2) = chiLaw k := by
  rw [Measure.map_map (by fun_prop) measurable_vectorize]
  unfold chiLaw
  congr 1
  ext z
  simp [Function.comp, vectorize, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

lemma sum_chi_of_char (h : Frame p V d L) {ν : ι → Measure Ω}
    [∀ i, IsProbabilityMeasure (ν i)] (Y : ι → Ω → Vec k) (hm : ∀ i, Measurable (Y i))
    (hc : ∀ i w, charFun ((ν i).map (Y i)) w =
      Complex.exp (-(varAt (p i) (V i) w:ℂ)/2)) :
    (Measure.pi ν).map (fun z => ‖∑ i, Y i (z i)‖^2) = chiLaw k := by
  have hi := iIndepFun_pi (μ := ν) (X := Y) (fun i => (hm i).aemeasurable)
  have hy (i) : (Measure.pi ν).map (fun z => Y i (z i)) = (ν i).map (Y i) := by
    rw [← (measurePreserving_eval ν i).map_eq, Measure.map_map (hm i) (measurable_pi_apply i)]
    rfl
  have he : (Measure.pi ν).map (fun z => ∑ i, Y i (z i)) =
      (normalProduct (Fin k)).map vectorize := by
    apply Measure.ext_of_charFun
    ext1 w
    have hm' (i) : AEMeasurable (fun z : ι → Ω => Y i (z i)) (Measure.pi ν) :=
      ((hm i).comp (measurable_pi_apply i)).aemeasurable
    rw [hi.charFun_map_fun_sum_eq_prod hm', Finset.prod_apply,
      vectorize_char, ← Complex.ofReal_pow, ← h.cov, Complex.ofReal_sum, ← sum_neg_distrib,
      sum_div, Complex.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [hy, hc]
  rw [← vec_chiLaw, ← he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end Score
end ReceiverTest
