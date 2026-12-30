module

public import MayerRatios.ShoreFolnerOverlap

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory Box
open scoped Classical
noncomputable section

namespace Coverage

variable {d : ℕ} {f : Space d → ℝ} {A : ℕ → Set (Space d)}

/-- Integrate the fraction of surviving translations against the infinite-volume kernel. -/
lemma kernel_limit (ι : Type) [Fintype ι] (hf : Repulsive f)
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) (hh : folner A) :
    Tendsto (fun n => (∫ x : Option ι → Space d, restricted (A n) f x) / volume.real (A n))
      atTop (𝓝 (∫ x, connectedKernel ι f x)) := by
  have hd (n) := disintegrate ι hf (ha n) (ENNReal.toReal_pos_iff.mp (hv n)).2.ne
  have he (n) : (∫ x : Option ι → Space d, restricted (A n) f x) / volume.real (A n) =
      ∫ x, overlap (A n) x * connectedKernel ι f x / volume.real (A n) := by
    rw [integral_div,(hd n).2]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖connectedKernel ι f x‖)
    (fun n => ((hd n).1.div_const _).aestronglyMeasurable)
    (connectedIntegrable ι hf).2.norm (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · obtain ⟨h₁,h₂⟩ := fraction_range (ha n) (hv n) x
    rw [mul_div_right_comm,norm_mul,Real.norm_of_nonneg h₁]
    exact mul_le_of_le_one_left (norm_nonneg _) h₂
  simpa only [mul_div_right_comm,one_mul] using
    (fraction_limit ha hv hh x).mul_const (connectedKernel ι f x)

end Coverage

/-- In a Følner sequence each fixed cluster recovers its bulk coefficient. -/
theorem folnerCoeff {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (hh : folner A) (k : ℕ) :
    Tendsto (fun n => clusterCoeff f (A n) k / volume.real (A n)) atTop (𝓝 (graphMayer f k)) := by
  cases k with
  | zero => simp [clusterCoeff,graphMayer]
  | succ k =>
    simp only [clusterCoeff,graphMayer,div_right_comm _ ((k+1).factorial:ℝ)]
    exact (Coverage.kernel_limit (Fin k) hf ha hv hh).div_const _

end
end MayerRatios.Shore
