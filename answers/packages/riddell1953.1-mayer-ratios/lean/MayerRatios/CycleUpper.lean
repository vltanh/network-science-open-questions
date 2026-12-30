module

public import MayerRatios.CycleUpperBound

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory Test Away Away.Weighted
open scoped Classical
noncomputable section

namespace LastStep

variable {d k : ℕ} {F h : Space d → ℝ}

def avoided (F h : Space d → ℝ) (z : (Fin k → Space d) × Space d) :=
  pinnedKernel F z.2 z.1 * h z.2

private lemma avoided_int (hF : Repulsive F) (hh : Repulsive h) (k : ℕ) :
    Integrable (avoided (k := k) F h) (volume.prod volume) := by
  have hm : Measurable (avoided (k := k) F h) :=
    (((kernel_meas hF unit_gate).comp measurable_fst).mul
      (Finset.measurable_prod _ fun i _ => measurable_const.sub (hF.meas.comp
        (((measurable_pi_apply i).comp measurable_fst).add measurable_snd)))).mul
      (hh.meas.comp measurable_snd)
  refine ((kernel_integral (Fin k) hF unit_gate).1.mul_prod hh.integrable).mono_nonneg
    hm.aestronglyMeasurable (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  · exact mul_nonneg (kernel_range hF z.2 z.1).1 (hh.nonneg _)
  exact mul_le_mul_of_nonneg_right (kernel_range hF z.2 z.1).2 (hh.nonneg _)

private lemma split (hF : Repulsive F) (hh : Repulsive h) (x : Fin k → Space d) :
    kernel F (fun _ => 1) x * penalty F h x =
      kernel F (fun _ => 1) x * mass h - ∫ b, avoided F h (x,b) := by
  have he (b) : avoided F h (x,b) =
      kernel F (fun _ => 1) x * (h b * background F b x) := by
    simp only [avoided,pinnedKernel]
    ring
  simp_rw [penalty,mul_sub,mul_one,he]
  rw [integral_sub hh.integrable (weighted_background_int hF hh x),integral_const_mul,mass,
    mul_sub]

lemma normalized (hF : Repulsive F) (hh : Repulsive h) (k : ℕ) :
    Integrable (fun x : Fin k → Space d => kernel F (fun _ => 1) x * penalty F h x) volume ∧
    (∫ x : Fin k → Space d, kernel F (fun _ => 1) x * penalty F h x) =
      k.factorial * (mass h * raw F k - impact F h k) := by
  have hi := avoided_int hF hh k
  have hv := (kernel_integral (Fin k) hF unit_gate).1.mul_const (mass h)
  have eq : (∫ z, avoided (k := k) F h z ∂volume.prod volume) = k.factorial * impact F h k := by
    rw [integral_prod_symm _ hi,impact,← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [avoided,integral_mul_const,norm_avoid _ hF,Fintype.card_fin]
    ring
  simp_rw [split hF hh]
  refine ⟨hv.sub hi.integral_prod_left,?_⟩
  rw [integral_sub hv hi.integral_prod_left,← integral_prod _ hi,eq,
    integral_mul_const,norm_kernel _ hF unit_gate,Fintype.card_fin,gated_one,raw]
  ring

end LastStep

theorem lossUpper {d : ℕ} {F h : Space d → ℝ} (hF : Repulsive F) (hh : Repulsive h)
    {D : ℝ} (hd : 0 ≤ D)
    (hD : ∀ v, (∫ u, F u * (∫ b, h b * F (u + v + b))) ≤ D) (k : ℕ) :
    mass h * raw F k - impact F h k ≤
      Nat.card (Tree (Fin k)) * (k : ℝ) * (mass F)^(k-1) * D := by
  have hp : 0 < mass F := hF.pos
  have hk : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨hi,he⟩ := LastStep.normalized hF hh k
  obtain ⟨hu,hb⟩ := LastStep.cost_estimate hF hh hD k
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hk)
  rw [← he]
  exact (integral_mono hi hu (LastStep.pointwise hF hh)).trans
    (hb.trans (le_mul_of_one_le_left (by positivity) hk))

end
end MayerRatios.Variation
