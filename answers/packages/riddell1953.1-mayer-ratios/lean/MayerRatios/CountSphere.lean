module

public import MayerRatios.Surface
public import MayerRatios.CountDeviations

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Counts

def trials (L : ℝ) := gasCoeff hardCore (Counts.freeCube L)

lemma law (L : ℝ) : Weights (trials L) where
  nonneg n := (Canon.gas_range sphereRepulsive measurableSet_Icc (isCompact_Icc.measure_ne_top) n).1
  pos := by rw [trials,freeCube,Canon.gas_zero _ measurableSet_Icc]; norm_num
  summable s := (Physical.partition_sum sphereRepulsive measurableSet_Icc
    (isCompact_Icc.measure_ne_top) s).summable

lemma speed_pos {L : ℝ} (hL : 1 ≤ L) : 0 < speed L := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  unfold speed closeDensity
  positivity

lemma grows {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) : Tendsto (fun j => speed (L j)) atTop atTop :=
  by
    exact ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hl).const_mul_atTop
      (by unfold closeDensity; positivity)

end Counts

/-- The free-cube count law for hard spheres, conditional on the bulk pressure limit. -/
theorem sphereDeviations {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun j => t j / L j) atTop (𝓝 0)) :
    Counts.largeDeviations (fun j => gasCoeff hardCore (Counts.freeCube (L j)))
      (fun j => Counts.speed (L j)) t := by
  apply countDeviations (fun j => (Counts.law (L j)).nonneg) (fun j => (Counts.law (L j)).pos)
    (fun j => (Counts.law (L j)).summable) (Counts.grows hL) ht (γ := γ)
  intro c hc
  refine cubeExcess hp hL (ht.const_mul_atTop hc) ?_
  simpa only [mul_zero,mul_div_assoc] using hs.const_mul c

end
end MayerRatios
