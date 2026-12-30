module

public import MayerRatios.RodsDefs
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Approx

open Concave

variable {τ : Measure ℝ} {m i : ℕ} {t : ℝ}

def index (m : ℕ) (t : ℝ) := ⌊(t-1)*(m:ℝ)⌋₊

lemma index_measurable (m : ℕ) : Measurable (index m) := by
  unfold index
  apply Measurable.nat_floor
  fun_prop

lemma index_mem (hm : 0 < m) (ht : t ∈ Mesh.cell m i) : index m t = i := by
  have hp : 0 < (m:ℝ) := by positivity
  have hl : 1 + (i:ℝ)/m ≤ t := ht.1
  have hu : t < 1 + ((i+1:ℕ):ℝ)/m := ht.2
  rw [Nat.cast_add_one] at hu
  have h1 : (i:ℝ) ≤ (t-1)*m := (div_le_iff₀ hp).mp (by linarith)
  have h2 : (t-1)*(m:ℝ) < i+1 := (lt_div_iff₀ hp).mp (by linarith)
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h1)).mpr ⟨h1, h2⟩

lemma sample_eq (hm : 0 < m) (ht : t ∈ Set.Icc (1:ℝ) 2) (g : ℕ → ℝ) :
    g (index m t) = ∑ i ∈ range (m+1), (Mesh.cell m i).indicator (fun _ => g i) t := by
  obtain ⟨i, hi, hti⟩ := Mesh.cover hm ht
  rw [sum_eq_single_of_mem i hi, Set.indicator_of_mem hti, index_mem hm hti]
  intro j _ hji
  apply Set.indicator_of_notMem
  intro htj
  exact hji ((index_mem hm htj).symm.trans (index_mem hm hti))

lemma sample_integral (ht : Thresholds 1 τ) (hm : 0 < m) (g : ℕ → ℝ) :
    ∫ t, g (index m t) ∂τ = ∑ i ∈ range (m+1), Mesh.weight τ 0 m i * g i := by
  have := ht.law
  have hb : ∀ᵐ t ∂τ, t ∈ Set.Icc (1:ℝ) 2 := by simpa only [mul_one] using ht.bounds
  have hi (i : ℕ) : Integrable ((Mesh.cell m i).indicator (fun _ => g i)) τ :=
    (integrable_const _).indicator measurableSet_Ico
  calc
    _ = ∫ t, ∑ i ∈ range (m+1), (Mesh.cell m i).indicator (fun _ => g i) t ∂τ :=
      integral_congr_ae (hb.mono fun _ h => sample_eq hm h g)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      refine sum_congr rfl (fun i h => ?_)
      rw [integral_indicator (show MeasurableSet (Mesh.cell m i) from measurableSet_Ico),
        setIntegral_const]
      simp [Mesh.weight, mem_range.mp h]

end Approx

end
end MayerRatios.Rods
