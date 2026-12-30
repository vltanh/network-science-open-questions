module

public import MayerRatios.Overlap

@[expose] public section

namespace MayerRatios.Box

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Test

variable {d : ℕ} {ι : Type} [Fintype ι] {f : Space d → ℝ} {D : Set (Space d)}

lemma measurable_kernel (hf : Repulsive f) : Measurable (connectedKernel ι f) := by
  unfold connectedKernel graphKernel
  exact Finset.measurable_sum _ fun _ _ => Finset.measurable_prod _ fun _ _ =>
    (hf.meas.comp ((pinned_meas _).sub (pinned_meas _))).neg

def restricted (D : Set (Space d)) (f : Space d → ℝ) (x : Option ι → Space d) :=
  inside D x * connectedKernel ι f (fun j => x (some j) - x none)

lemma shift (D : Set (Space d)) (f : Space d → ℝ) (x : ι → Space d) (a : Space d) :
    restricted D f (translate x a) = inside D (translate x a) * connectedKernel ι f x := by
  rw [restricted]
  congr 2
  funext j
  change x j + a - (0 + a) = x j
  simp

lemma disintegrate (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    Integrable (fun x : ι → Space d => overlap D x * connectedKernel ι f x) volume ∧
    (∫ x : Option ι → Space d, restricted D f x) =
      ∫ x : ι → Space d, overlap D x * connectedKernel ι f x := by
  have he := translate_preserves ι d
  have hm : Measurable (restricted (ι := ι) D f) := by
    refine (confined hD).mul ((measurable_kernel hf).comp ?_)
    exact Measurable.of_eval fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hu : Integrable (D.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hD).mpr (integrableOn_const hV)
  have hi : Integrable (restricted D f ∘ fun z : (ι → Space d) × Space d =>
      translate z.1 z.2) (volume.prod volume) := by
    refine (((connectedIntegrable ι hf).2.norm).mul_prod hu).mono'
      (hm.comp he.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Function.comp_apply,shift,norm_mul,Real.norm_of_nonneg (confines D _).1,mul_comm]
    exact mul_le_mul_of_nonneg_left (anchor D z.1 z.2) (norm_nonneg _)
  have h (x : ι → Space d) :
      (∫ a, restricted D f (translate x a)) = overlap D x * connectedKernel ι f x := by
    simp_rw [shift,integral_mul_const,overlap]
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall h),?_⟩
  conv_lhs => rw [← he.map_eq,integral_map he.measurable.aemeasurable hm.aestronglyMeasurable]
  exact (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall h))

lemma absolute (ι : Type) [Fintype ι] (hf : Repulsive f) :
    (∫ x, |connectedKernel ι f x|) = |∫ x, connectedKernel ι f x| := by
  have h : ∀ x, |connectedKernel ι f x| = (-1:ℝ)^Fintype.card ι * connectedKernel ι f x := by
    intro x
    have hp := positive hf unit_gate x
    rw [constant] at hp
    exact (show |(-1:ℝ)^Fintype.card ι * connectedKernel ι f x| = |connectedKernel ι f x|
      by simp [abs_mul]).symm.trans (abs_of_nonneg hp)
  have hv : 0 ≤ (-1:ℝ)^Fintype.card ι * ∫ x, connectedKernel ι f x := by
    rw [← integral_const_mul]
    exact integral_nonneg fun x => (h x) ▸ abs_nonneg _
  simp_rw [h,integral_const_mul]
  rw [← abs_of_nonneg hv]
  simp [abs_mul]

lemma bound (ι : Type) [Fintype ι] (hf : Repulsive f)
    (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    |∫ x : Option ι → Space d, restricted D f x| ≤
      volume.real D * |∫ x, connectedKernel ι f x| := by
  obtain ⟨ha,hi⟩ := disintegrate ι hf hD hV
  rw [hi,← absolute ι hf,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ha.norm
    ((connectedIntegrable ι hf).2.abs.const_mul _) ?_)
  intro x
  have h := overlap_range hD hV x
  dsimp only
  rw [norm_mul,Real.norm_of_nonneg h.1,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)


lemma limit (ι : Type) [Fintype ι] (hf : Repulsive f) :
    Tendsto (fun N => (∫ x : Option ι → Space d, restricted (cube d N) f x) / (N:ℝ)^d)
      atTop (𝓝 (∫ x, connectedKernel ι f x)) := by
  have hh (N) := disintegrate ι hf (D := cube d N) measurableSet_Icc (cubeFinite d N)
  have eq (N) : (∫ x : Option ι → Space d, restricted (cube d N) f x) / (N:ℝ)^d =
      ∫ x, overlap (cube d N) x * connectedKernel ι f x / (N:ℝ)^d := by
    rw [integral_div,(hh N).2]
  simp_rw [eq]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖connectedKernel ι f x‖)
    (fun N => ((hh N).1.div_const _).aestronglyMeasurable)
    (connectedIntegrable ι hf).2.norm (fun N => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [mul_div_right_comm,norm_mul,Real.norm_of_nonneg (fraction x N).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (fraction x N).2
  simpa only [mul_div_right_comm,one_mul] using (coverage x).mul_const (connectedKernel ι f x)

end
end MayerRatios.Box

namespace MayerRatios

open MeasureTheory Filter Topology

/-- Finite-volume connected coefficients are dominated by the infinite-volume ones. -/
theorem volumeBound {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {D : Set (Space d)} (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (n : ℕ) :
    |clusterCoeff f D n| ≤ volume.real D * |mayer f n| := by
  rw [← graphMayer_eq_mayer hf]
  cases n with
  | zero => simp [clusterCoeff,graphMayer]
  | succ n =>
    rw [clusterCoeff,graphMayer,abs_div,abs_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Box.bound (Fin n) hf hD hV) (abs_nonneg _)

/-- Coefficientwise pressure in growing boxes. -/
theorem volumeLimit {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    Tendsto (fun N => clusterCoeff f (cube d N) n / (N:ℝ)^d) atTop
      (𝓝 (graphMayer f n)) := by
  cases n with
  | zero => simp [clusterCoeff,graphMayer]
  | succ n =>
    simp only [clusterCoeff,graphMayer,div_right_comm _ ((n+1).factorial:ℝ)]
    exact (Box.limit (Fin n) hf).div_const _

end MayerRatios
