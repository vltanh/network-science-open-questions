module

public import Entrance.ForwardPairs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Fluctuation

def delta (z w : MassSpace) := min 1 (dist z w)

lemma delta_nonneg (z w : MassSpace) : 0 ≤ delta z w := le_min zero_le_one dist_nonneg

lemma delta_abs (z w : MassSpace) : |delta z w| ≤ 1 := by
  rw [abs_of_nonneg (delta_nonneg z w)]
  exact min_le_left _ _

lemma delta_triangle (z x w : MassSpace) : delta x w ≤ delta z x + delta z w := by
  unfold delta
  rcases le_total 1 (dist z x) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (delta_nonneg _ _))
  rcases le_total 1 (dist z w) with g|g
  · rw [min_eq_left g]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (delta_nonneg _ _))
  rw [min_eq_right h,min_eq_right g,dist_comm z x]
  exact (min_le_right _ _).trans (dist_triangle _ _ _)

lemma delta_cont : Continuous (fun p : MassSpace × MassSpace => delta p.1 p.2) := by
  unfold delta
  fun_prop

lemma step_cont (k : ℕ) : Continuous (step (k := k)) := by
  refine continuous_pi fun i => ?_
  simp only [step]
  split <;> fun_prop

lemma sample_cont (k : ℕ) : Continuous (fun y : Fin k → ℝ => sorted (step y)) :=
  (sortedContinuous k).comp (step_cont k)

lemma levels_pos {k : ℕ} {T : ℝ} (hT : 0 < T) (i : Fin k) : 0 < levels T k i := by
  have : 0 < k := Nat.zero_lt_of_lt i.isLt
  unfold levels
  positivity

lemma measurable_sample {Ω : Type} [MeasurableSpace Ω] (M : Ω → ℝ → ℝ)
    (hm : ∀ s, 0 < s → Measurable (fun ω => M ω s)) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    letI := borel MassSpace
    Measurable (fun ω => sample T k (M ω)) := by
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  exact (sample_cont k).measurable.comp (Measurable.of_eval fun i =>
    hm (levels T k i) (levels_pos hT i))

namespace Estimates

variable {n k : ℕ} {z : Fin n → ℝ} {T h : ℝ}

lemma delta_int (hz : ∀ i, 0 < z i) (hT : 0 < T) (k : ℕ) :
    Integrable (fun a => delta (sorted z) (sample T k (work z a))) (clocks z) := by
  let := is_prob hz
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  have hm := measurable_sample (work z) (fun _ _ =>
    measurable_work z (a := id) (fun i => measurable_pi_apply i) measurable_const) hT k
  apply Integrable.of_bound (C := 1) _ (Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs]
    exact delta_abs _ _)
  have hx : Continuous (delta (sorted z)) := by unfold delta; fun_prop
  exact (hx.measurable.comp hm).aestronglyMeasurable

def Fine (T h : ℝ) (k : ℕ) :=
  T^2/k * (2*h^2+(T*h^2/2)^2)^2 ≤ h^2

lemma fine_bound (hz : ∀ i, 0 < z i) (hT : 0 < T) (h₀ : 0 < h) (hk : 0 < k)
    (hf : Fine T h k) (hm : meanSquareTail z T ≤ h^2)
    (hg : ∑ i, z i ^ 2 ≤ 2*h^2+(T*h^2/2)^2) :
    (∫ a, delta (sorted z) (sample T k (work z a)) ∂clocks z) ≤ 3*h := by
  let := is_prob hz
  have hu : Integrable (fun a => missed z a T) (clocks z) ∧
      (∫ a, missed z a T ∂clocks z) = meanSquareTail z T :=
    weighted_tail hz hT.le fun i => z i ^ 2
  have hc := mean_collisions hz hT hk
  have hd := delta_int hz hT k
  have hl : (∫ a, h * delta (sorted z) (sample T k (work z a)) ∂clocks z) ≤
      ∫ a, h^2 + (missed z a T + collisions z a T k) ∂clocks z := by
    apply integral_mono_ae (hd.const_mul h) ((integrable_const _).add (hu.1.add hc.1))
    filter_upwards [positive hz] with a ha
    simp only [Pi.add_apply]
    let r := dist (sorted z) (sample T k (work z a))
    have he : h*r ≤ h^2+r^2 := by nlinarith [sq_nonneg (r-h)]
    exact (mul_le_mul_of_nonneg_left (min_le_right 1 r) h₀.le).trans
      (he.trans (add_le_add le_rfl (sort_cost_strong hz ha hT hk)))
  have hu' : Integrable (fun a => missed z a T + collisions z a T k) (clocks z) := hu.1.add hc.1
  rw [integral_const_mul,integral_add (integrable_const _) hu',integral_const,
      probReal_univ,one_smul,integral_add hu.1 hc.1,hu.2] at hl
  have hc' : (∫ a, collisions z a T k ∂clocks z) ≤ h^2 :=
    hc.2.trans (le_trans (by gcongr) hf)
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hl,hc',hm]

lemma conditional_bound (hz : ∀ i, 0 < z i) (hT : 0 < T) (h₀ : 0 < h) (hk : 0 < k)
    (ht : 8 ≤ T^2*h^2) (hf : Fine T h k) :
    (∫ a, delta (sorted z) (sample T k (work z a)) ∂clocks z) ≤
      3*h + 2 * ∫ a, clip (h^2) (work z a T / T) ∂clocks z := by
  let := is_prob hz
  have hu : (∫ a, delta (sorted z) (sample T k (work z a)) ∂clocks z) ≤ 1 := by
    have h₁ := integral_mono (delta_int hz hT k) (integrable_const (1:ℝ))
      (fun _ => min_le_left _ _)
    simpa using h₁
  rcases le_total (h^2) (meanSquareTail z T) with hh|hh
  · exact hu.trans ((high_tail hz hT (by positivity) ht hh).trans
      (le_add_of_nonneg_left (by positivity)))
  rcases le_total (2*h^2+(T*h^2/2)^2) (∑ i, z i ^ 2) with hg|hg
  · exact hu.trans ((small_tail hz hT (by positivity) hh hg).trans
      (le_add_of_nonneg_left (by positivity)))
  exact (fine_bound hz hT h₀ hk hf hh hg).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg fun a => clip_nonneg _ _)))

lemma row_pos (A : GraphArray) (r : ℕ) (G : SimpleGraph (Fin (A.N r))) :
    ∀ i, 0 < componentRow (A.x r) G i := by
  intro i
  refine sum_pos (fun j _ => A.pos r j) ?_
  obtain ⟨j,hj⟩ := ((Fintype.equivFin G.ConnectedComponent).symm i).exists_rep
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,(Fintype.equivFin _).eq_symm_apply.mp hj⟩⟩

lemma sum_one (A : GraphArray) (r : ℕ) : ∑ G, A.ν r G = 1 := by
  simpa [avoidsEdges] using (A.edges r).2 ∅ (by simp)

def risk (A : GraphArray) (r : ℕ) (T : ℝ) (k : ℕ) :=
  experiment A r fun z M => delta z (sample T k M)

/-- The sorted sample recovers the component masses when the
terminal marked mass is sublinear in the horizon. See `lem:risk`. -/
theorem sampleRisk (A : GraphArray) (r : ℕ) (h₀ : 0 < h) (hT : 0 < T)
    (hk : 0 < k) (ht : 8 ≤ T^2*h^2) (hf : Fine T h k) :
    risk A r T k ≤ 3*h + 2 * experiment A r (fun _ M => clip (h^2) (M T / T)) := by
  unfold risk experiment
  rw [← one_mul (3*h),← sum_one A r,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro G _
  rw [mul_left_comm (2:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (conditional_bound (row_pos A r G) hT h₀ hk ht hf)
    ((A.edges r).1 G)

end Estimates
end Forward
end Entrance
