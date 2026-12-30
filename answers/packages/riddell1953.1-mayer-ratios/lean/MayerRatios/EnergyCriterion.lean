module

public import MayerRatios.EnergyStep
public import MayerRatios.EnergyGap
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

lemma energy_approach {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H)
    (he : Tendsto (fun j => energy (g j - f)) atTop (𝓝 0))
    {y z : ℝ} (hy : 0 < y) (hyz : y < z) (hz : z < radius f)
    (h : shiftedPoint f H y < shiftedPoint f H z) :
    Tendsto (fun j => densityAbs (g j) (shiftedPoint f H y)) atTop (𝓝 (densityAbs f y)) := by
  let q := shiftedPoint f H y / shiftedPoint f H z
  have hp : 0 < q := div_pos (shift_pos _ _ hy) (shift_pos _ _ (hy.trans hyz))
  have hq : q < 1 := (div_lt_one (shift_pos _ _ (hy.trans hyz))).mpr h
  let u := fun i : ℕ => densityAbs f z * q^i
  obtain ⟨hu₀,hu₁,hu₂⟩ := cap_sums hp.le hq (densityAbs f z)
  let K := H * ∑' i, weighted u i
  let C := mass f + H
  let v := fun (j i : ℕ) => min (i * weighted u i)
    (cycleCost C y i * energyScale C (energy (g j - f)))
  have hA := density_pos hd hf hy (hyz.trans hz)
  let p := fun j => parcel f (g j) H (densityAbs f y) y
  have ht (j) : Path (p j) H (densityAbs f y) 1 :=
    tracks hd hf (hg j) (hle j) (fun x => (sub_le_self _ (hf.nonneg x)).trans ((hg j).le_one x))
      (hm j) hy _
  have hu (j) (t) (hs : t ∈ Set.Icc (0:ℝ) 1) (n) : p j t n ≤ u n :=
    parcel_cap hd hf (hg j) (hle j) hH (hm j) hy hyz hz h t hs n
  have hbound (j) (t) (hs : t ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :
      lostRate (p j) H (densityAbs f y) t i ≤ v j i := by
    refine le_min ?_ (lost_upper hd hf (hg j) (hle j) hH (hm j) hy hA.le hs i)
    refine (lost_bounds (ht j) hs i).2.trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left
      (Path.wbound (ht j) (hu j) (Set.Ioo_subset_Icc_self hs) i).2 (by positivity)
  have hv (j i) : 0 ≤ v j i := by
    have hs : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
    exact (lost_bounds (ht j) hs i).1.trans (hbound j _ hs i)
  have htend : Tendsto (fun j => ∑' i, v j i) atTop (𝓝 0) := by
    have hi (i : ℕ) : Tendsto (fun j => v j i) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun j => cycleCost C y i * energyScale C (energy (g j - f))) ?_
        (fun j => hv j i) (fun j => min_le_right _ _)
      simpa only [mul_zero,zero_mul,Real.sqrt_zero,energyScale] using
        ((((he.mul_const (C^3)).sqrt).const_mul C).sqrt).const_mul (cycleCost C y i)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := v) (g := fun _ => 0) hu₂ hi (Eventually.of_forall fun j i =>
        (Real.norm_of_nonneg (hv j i)).trans_le (min_le_left _ _))
  have hpair (j) :
      0 ≤ densityAbs f y - densityAbs (g j) (shiftedPoint f H y) ∧
      densityAbs f y - densityAbs (g j) (shiftedPoint f H y) ≤
        (∑' i, v j i) * Real.exp (K+1) := by
    have h₀ := density_sum hd hf hy.le (hyz.trans hz)
    rw [←parcel_zero f (g j) H (densityAbs f y)] at h₀
    have hs : Summable (v j) := Summable.of_nonneg_of_le (hv j) (fun i => min_le_left _ _) hu₂
    have h' := Path.uniform_error (ht j) (hu j) hu₀ hu₁ hH.le hA.le h₀ hs (hbound j)
    dsimp only [p] at h'
    rw [parcel_one] at h'
    exact h'
  have hu' := htend.mul_const (Real.exp (K+1))
  rw [zero_mul] at hu'
  have h' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu'
    (fun j => (hpair j).1) (fun j => (hpair j).2)
  simpa only [sub_zero, sub_sub_cancel] using h'.const_sub (densityAbs f y)

/-- The radius converges to its infimum precisely for additions of vanishing additive energy. -/
theorem energyCriterion {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H) :
    Tendsto (fun j => radius (g j)) atTop (𝓝 (limitingRadius f H)) ↔
      Tendsto (fun j => energy (g j - f)) atTop (𝓝 0) := by
  refine ⟨energyNecessary hd hf hH g hg hle hm,fun he => ?_⟩
  obtain ⟨a,ha,heq,hdx,hx⟩ := criticalPoint hd hf hH
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun j => ?_),fun b hb => ?_⟩
  · exact hb.trans (unattained hd hf (hg j) (hle j) hH (hm j))
  refine radius_eventually_lt hd hf ha hdx hx (heq.trans_lt hb) g hg ?_
  intro y hy
  exact energy_approach hd hf hH g hg hle hm he hy.1 hy.2 ha.2
    (hx (Set.Ioo_subset_Icc_self hy) ⟨ha.1.le,le_rfl⟩ hy.2)

end
end MayerRatios
