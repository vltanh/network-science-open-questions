module

public import ReceiverTest.ScoreWaves

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {k : ℕ} {p : ι → State → ℝ} {V : ι → State → Vec k} {d L : ℝ}
    {Y : ι → Ω → Vec k}

def total (Y : ι → Ω → Vec k) (z : ι → Ω) := ∑ i, Y i (z i)

def diagonal (Y : ι → Ω → Vec k) (z : ι → Ω) := ∑ i, ‖Y i (z i)‖^2

def offDiagonal (Y : ι → Ω → Vec k) (z : ι → Ω) := ‖total Y z‖^2 - diagonal Y z

lemma measurable_total (hm : ∀ i, Measurable (Y i)) : Measurable (total Y) := by
  unfold total
  fun_prop

lemma measurable_diagonal (hm : ∀ i, Measurable (Y i)) : Measurable (diagonal Y) := by
  unfold diagonal
  fun_prop

lemma measurable_offDiagonal (hm : ∀ i, Measurable (Y i)) : Measurable (offDiagonal Y) := by
  have ht := measurable_total hm
  have hd := measurable_diagonal hm
  unfold offDiagonal
  fun_prop

variable {ν : ι → Measure Ω} [∀ i, IsProbabilityMeasure (ν i)]

lemma diagonal_memLp (hy : ∀ i, Block (ν i) (Y i) (p i) (V i)) :
    MemLp (diagonal Y) 2 (Measure.pi ν) :=
  memLp_finsetSum _ fun i _ => (hy i).memLp_sq.comp_measurePreserving (measurePreserving_eval ν i)

lemma diagonal_mean (h : Frame p V d L) (hy : ∀ i, Block (ν i) (Y i) (p i) (V i)) :
    (∫ z, diagonal Y z ∂Measure.pi ν) = k := by
  have hx (i) := (hy i).comp (measurePreserving_eval ν i)
  unfold diagonal
  rw [integral_finsetSum _ (fun i _ => (hx i).memLp_sq.integrable (by norm_num)), ← energy_sum h]
  exact sum_congr rfl fun i _ => (hx i).energy

lemma diagonal_variance (h : Frame p V d L) (hy : ∀ i, Block (ν i) (Y i) (p i) (V i)) :
    (∫ z, (diagonal Y z - k)^2 ∂Measure.pi ν) ≤ 3*L*k/d := by
  have hm := measurable_diagonal (fun i => (hy i).measurable)
  have hv := variance_sum_pi (μ := ν) (X := fun i z => ‖Y i z‖^2) (fun i => (hy i).memLp_sq)
  rw [Finset.sum_fn] at hv
  change Var[diagonal Y; Measure.pi ν] = _ at hv
  rw [variance_eq_integral hm.aemeasurable, diagonal_mean h hy] at hv
  rw [hv, le_div_iff₀ (zero_lt_one.trans_le h.degree), ← energy_sum h, sum_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := variance_le_expectation_sq (μ := ν i)
    (X := fun z => ‖Y i z‖^2) (hy i).memLp_sq.aestronglyMeasurable
  simp only [Pi.pow_apply, ← pow_mul, show (2:ℕ)*2 = 4 by decide] at he
  linarith only [mul_le_mul_of_nonneg_right (he.trans (hy i).fourth)
    (zero_le_one.trans h.degree), fourthEnergy_le h i]

lemma diagonal_abs (h : Frame p V d L) (hy : ∀ i, Block (ν i) (Y i) (p i) (V i)) :
    (∫ z, |diagonal Y z - k| ∂Measure.pi ν) ≤ Real.sqrt (3*L*k/d) := by
  have hf : MemLp (fun z => |diagonal Y z - k|) 2 (Measure.pi ν) :=
    ((diagonal_memLp hy).sub (memLp_const (k:ℝ))).abs
  have he := scalar_cauchy hf (memLp_const (1:ℝ)) (fun _ => abs_nonneg _) (fun _ => zero_le_one)
  simpa using he.trans (show Real.sqrt (∫ z, |diagonal Y z - k|^2 ∂Measure.pi ν) *
      Real.sqrt (∫ _ : ι → Ω, (1:ℝ)^2 ∂Measure.pi ν) ≤ Real.sqrt (3*L*k/d) by
    simpa using Real.sqrt_le_sqrt (diagonal_variance h hy))

def quadraticWave (ν : ι → Measure Ω) (Y : ι → Ω → Vec k) (t : ℝ) :=
  ∫ z, wave t (‖total Y z‖^2) ∂Measure.pi ν

def offWave (ν : ι → Measure Ω) (Y : ι → Ω → Vec k) (t : ℝ) :=
  ∫ z, wave t (offDiagonal Y z) ∂Measure.pi ν

lemma remove_diagonal (h : Frame p V d L) (hy : ∀ i, Block (ν i) (Y i) (p i) (V i)) (t : ℝ) :
    ‖quadraticWave ν Y t - wave t k * offWave ν Y t‖ ≤ |t| * Real.sqrt (3*L*k/d) := by
  have ht := measurable_total (fun i => (hy i).measurable)
  have ho := measurable_offDiagonal (fun i => (hy i).measurable)
  have hf : Integrable (fun z => |diagonal Y z - k|) (Measure.pi ν) :=
    ((diagonal_memLp hy).sub (memLp_const (k:ℝ))).abs.integrable (by norm_num)
  unfold quadraticWave offWave
  rw [← integral_const_mul, ← integral_sub (wave_integrable t (by fun_prop))
    ((wave_integrable t ho).const_mul _)]
  refine (norm_integral_le_of_norm_le (hf.const_mul |t|) ?_).trans ?_
  · refine Eventually.of_forall fun z => ?_
    rw [← wave_add]
    apply (wave_norm_sub _ _ _).trans
    have he : ‖total Y z‖^2 - ((k:ℝ)+offDiagonal Y z) = diagonal Y z - k := by
      unfold offDiagonal
      ring
    rw [he]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (diagonal_abs h hy) (abs_nonneg _)

end Score
end ReceiverTest
