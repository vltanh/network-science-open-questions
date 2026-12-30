module

public import MayerRatios.ShoreFolnerDisk

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

/-- A single summable majorant controls the full disk for a Følner sequence. -/
theorem folnerDisk {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (hh : folner A) :
    TendstoUniformlyOn (fun n z => clusterSum f (A n) z / (volume.real (A n) : ℂ))
      (fun z => ∑' k, (graphMayer f k : ℂ) * z^k) atTop {z : ℂ | ‖z‖ ≤ radius f} := by
  let v := fun n k => clusterCoeff f (A n) k / volume.real (A n)
  have he (n) (z : ℂ) : clusterSum f (A n) z / (volume.real (A n) : ℂ) =
      ∑' k, (v n k : ℂ) * z^k := by
    rw [clusterSum,← tsum_div_const]
    exact tsum_congr fun k => by simp [v,div_mul_eq_mul_div]
  have hb (n k) : |v n k| ≤ |graphMayer f k| := by
    rw [graphMayer_eq_mayer hf]
    dsimp only [v]
    rw [abs_div,abs_of_pos (hv n),div_le_iff₀ (hv n),mul_comm]
    exact volumeBound hf (ha n) (ENNReal.toReal_pos_iff.mp (hv n)).2.ne k
  simp_rw [he]
  refine Coverage.disk_limit (activityLaw hd hf).1.le ?_ hb (folnerCoeff hf ha hv hh)
  rw [graphMayer_eq_mayer hf]
  exact (Finite.absoluteBulk hd hf).1

end
end MayerRatios.Shore
