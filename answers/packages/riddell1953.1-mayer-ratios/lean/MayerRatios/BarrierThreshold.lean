module

public import MayerRatios.ThresholdCut
public import MayerRatios.BarrierLap
public import MayerRatios.BarrierFluid

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold
variable {h p : ℝ}

def mixture (h p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1:ℝ) +
  ENNReal.ofReal (1-p) • Measure.dirac (1+h)

lemma mixture_mass (hp : 0 < p) (hp' : p ≤ 1) :
    ENNReal.ofReal p + ENNReal.ofReal (1-p) = 1 := by
  rw [← ENNReal.ofReal_add hp.le (sub_nonneg.mpr hp'),add_sub_cancel,ENNReal.ofReal_one]

lemma mixture_law (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    Thresholds 1 (mixture h p) := by
  refine ⟨one_pos,⟨?_⟩,?_,?_⟩
  · simpa [mixture,add_apply,smul_apply] using mixture_mass hp hp'
  · rw [ae_iff]
    have hu : 1+h ≤ 2 := by linarith
    simp [mixture,add_apply,smul_apply,
      Set.indicator,hu,hh.le]
  intro b hb
  rw [mixture,add_apply,smul_apply,Measure.dirac_apply_of_mem
    (show (1:ℝ) ∈ Set.Iio b from hb),smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_pos.mpr hp).trans_le le_self_add

lemma mixture_gas (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1) :
    thresholdGas (mixture h p) = barrier h p := by
  funext x
  simp only [thresholdGas,barrier,Measure.real,mixture,add_apply,smul_apply,
    smul_eq_mul,Measure.dirac_apply' _ measurableSet_Iic,Set.indicator_apply,Set.mem_Iic]
  split_ifs <;> first | linarith | simp [mixture_mass hp hp',ENNReal.toReal_ofReal hp.le]

lemma mixture_transform (h : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (s : ℂ) :
    F (mixture h p) (-s) = B h p s := by
  unfold F mixture
  rw [integral_add_measure,integral_smul_measure,integral_smul_measure,integral_dirac,
    integral_dirac,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (sub_nonneg.mpr hp'),
    Complex.real_smul,Complex.real_smul]
  · simp [B]
    left
    congr 1
    ring
  all_goals exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

def square (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) : Fluid :=
  ⟨mixture h p,mixture_law hh hw hp hp',barrier h p,B h p,(mixture_gas hh hp hp').symm,
    fun s => (mixture_transform h hp hp' s).symm⟩

lemma barrier_branch (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (cut (radius (barrier h p))) ∧
      (∀ z ∈ cut (radius (barrier h p)), H h p z (P z) = 0) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi) ∧
      ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re := by
  have ht := mixture_law hh hw hp hp'
  have hf := branch ht
  rw [mixture_gas hh hp hp'] at hf
  obtain ⟨P,ha,he,hi,hr⟩ := hf
  refine ⟨P,ha,fun z hz => sub_eq_zero.mpr ?_,fun z hz => ?_,fun x hx => ?_⟩
  · rw [← mixture_transform h hp hp']
    exact he z hz
  · simpa only [div_one] using hi z hz
  have hu := hr (Real.log x)
  have hv := (threshold_pressure ht (Real.log x)).1
  rw [mixture_gas hh hp hp'] at hv
  rw [Real.exp_log hx] at hu
  rw [hu,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,hv⟩

end
end MayerRatios.Barrier
