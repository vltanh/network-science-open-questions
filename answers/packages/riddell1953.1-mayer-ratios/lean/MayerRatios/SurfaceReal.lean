module

public import MayerRatios.EnclosureRegion

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Counts Packing Shore

/-- Free samples with arbitrary real side length. The outer cube has a collar of width one. -/
theorem cubeSurfaceReal (L : ℝ) (hL : 1 ≤ L) (t : ℝ) :
    let p := physicalPressure hardCore t
    p ≤ logPartition hardCore (freeCube L) t / L^3 ∧
      logPartition hardCore (freeCube L) t / L^3 ≤ (1 + 2 / L)^3 * p := by
  let D := freeCube L
  let B := Set.Icc (fun _ : Fin 3 => (-1:ℝ)) (fun _ => L+1)
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hd : Region D := ⟨measurableSet_Icc, isCompact_Icc.measure_ne_top⟩
  have hb : Region B := ⟨measurableSet_Icc, isCompact_Icc.measure_ne_top⟩
  have hs : D ⊆ B := Set.Icc_subset_Icc (fun _ => neg_nonpos.mpr zero_le_one)
    (fun _ => le_add_of_nonneg_right zero_le_one)
  have hn (x : Space 3) (hx : x ∈ D) (y : Space 3) (hy : y ∉ B) : hardCore (x-y) = 0 := by
    by_contra h
    have ht : (∑ j, ((x-y) j)^2) < 1 := of_not_not fun he => h (ite_eq_right he)
    have hm (j : Fin 3) : -1 < x j - y j ∧ x j - y j < 1 := by
      have h₁ := (single_le_sum (f := fun k => ((x-y) k)^2) (fun _ _ => sq_nonneg _)
        (mem_univ j)).trans_lt ht
      change (x j - y j)^2 < 1 at h₁
      constructor <;> nlinarith
    apply hy
    constructor
    · intro j
      have hj : 0 ≤ x j := hx.1 j
      exact show -1 ≤ y j by linarith [(hm j).2]
    · intro j
      have hj : x j ≤ L := hx.2 j
      exact show y j ≤ L+1 by linarith [(hm j).1]
  have h := Enclosure.sandwich (q := gasCoeff hardCore D) hd hd hb hs hn
    (fun _ => ⟨le_rfl, le_rfl⟩) t
  have hv : volume.real D = L^3 := by
    have h' : (0 : Space 3) ≤ (fun _ => L) := fun _ => hpos.le
    simp [D,freeCube,Measure.real,Real.volume_Icc_pi_toReal h']
  have hv' : volume.real B = (L+2)^3 := by
    have h' : (fun _ : Fin 3 => (-1:ℝ)) ≤ (fun _ => L+1) := fun _ => by linarith
    simp [B,Measure.real,Real.volume_Icc_pi_toReal h']
    ring
  rw [hv,hv'] at h
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h.1),
    (div_le_iff₀ (by positivity)).mpr (h.2.trans_eq ?_)⟩
  field_simp

end
end MayerRatios
