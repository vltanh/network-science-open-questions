module

public import ReceiverTest.GaussianCDF
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma normal_cdf_of_char {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → ℝ) (m s : ℕ → ℝ) (v : ℝ)
    (hX : ∀ n, Measurable (X n)) (hs : ∀ n, 0 ≤ s n) (he : ∀ᶠ n in atTop, 0 < s n)
    (hv : 0 < v)
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun ((P n).map (fun ω => (X n ω-m n)/s n)) t)
      atTop (𝓝 (Complex.exp (-(v:ℂ) * (t:ℂ)^2 / 2)))) :
    Tendsto (fun n => kolmogorov (fun x => (P n).real {ω | X n ω ≤ m n + s n*x})
      (fun x => normalCDF (x/Real.sqrt v))) atTop (𝓝 0) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(P n).map (fun ω => (X n ω-m n)/s n),inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v.toNNReal,inferInstance⟩
  have hw : Tendsto μ atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    dsimp only [ν,μ,ProbabilityMeasure.coe_mk]
    rw [charFun_gaussianReal,Real.coe_toNNReal _ hv.le]
    simpa only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,neg_mul,neg_div] using hchar t
  have : NullSingletonClass (gaussianReal 0 v.toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hv).ne'
  refine kol_normal_of_pointwise hv (fun _ => unit_probability _ _) ?_ ?_
  · intro n a b hab
    refine measureReal_mono ?_
    intro ω hω
    exact le_trans hω (add_le_add_right (mul_le_mul_of_nonneg_left hab (hs n)) _)
  intro x
  have hnull : (ν : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    dsimp only [ν,ProbabilityMeasure.coe_mk]
    rw [frontier_Iic,measure_singleton]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hnull
  rw [← gaussian_cdf v hv x]
  apply Tendsto.congr' _ ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp)
  filter_upwards [he] with n hn
  dsimp only [μ,Function.comp_apply,ProbabilityMeasure.coe_mk,measureReal_def]
  have hmeas : Measurable (fun ω => (X n ω - m n)/s n) := ((hX n).sub measurable_const).div_const _
  rw [Measure.map_apply hmeas measurableSet_Iic]
  congr 2
  ext ω
  change (X n ω - m n)/s n ≤ x ↔ X n ω ≤ m n + s n*x
  rw [div_le_iff₀ hn,sub_le_iff_le_add,mul_comm,add_comm]

lemma char_product_sum {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (f : E → ℝ) (hf : Measurable f) (n : ℕ) (s t : ℝ) :
    charFun ((Measure.pi fun _ : Fin n => P).map (fun X => (∑ j, f (X j))/s)) t =
      (charFun (P.map f) (t/s)) ^ n := by
  let μ := fun _ : Fin n => P
  let Y (i : Fin n) (ω : Fin n → E) := f (ω i)
  have hY (i : Fin n) : Measurable (Y i) := hf.comp (measurable_pi_apply i)
  have hi : iIndepFun Y (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => f) fun _ => hf.aemeasurable
  have he (i) : (Measure.pi μ).map (Y i) = P.map f := by
    rw [show Y i = f ∘ Function.eval i from rfl,
      ← Measure.map_map hf (measurable_pi_apply i),(measurePreserving_eval μ i).map_eq]
  have hm : Measurable (fun ω => ∑ j, Y j ω) := Finset.measurable_fun_sum _ fun j _ => hY j
  rw [show (fun X : Fin n → E => (∑ j, f (X j))/s) = (fun X => s⁻¹*(∑ j, Y j X)) by
    funext X; rw [div_eq_inv_mul]]
  change charFun ((Measure.pi μ).map _) _ = _
  rw [charFun_map_mul_comp hm.aemeasurable,hi.charFun_map_fun_sum_eq_prod
    (fun i => (hY i).aemeasurable)]
  simp only [he,prod_const,card_univ,Fintype.card_fin,Pi.pow_apply,div_eq_inv_mul]

end ReceiverTest
