module

public import MayerRatios.EnergyRadius
public import MayerRatios.CycleMixed
public import MayerRatios.CycleLower

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

/-- Loss in the radius estimate from the closed path with four edges. -/
theorem energyGap {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {H : ℝ} (hH : 0 < H) (hm : mass g - mass f = H)
    {T : ℝ} (hT : T ∈ Set.Ioo (0:ℝ) 1) {y : ℝ} (hy : y ∈ Set.Ioo 0 (radius f))
    (he : shiftedPoint f H y = limitingRadius f H) :
    let z := shiftedPoint f (T*H) y
    (1-T) * H * T^4 * z^4 * energy (g-f) / 4 ≤
      Real.log (radius g / limitingRadius f H) := by
  intro z
  have hh := (added_repulsive hf hg hfg hH hm).1
  have hpos := energyPos hh
  have hl (t) (ht : t ∈ Set.Ioo (0:ℝ) T) :
      t^3 * energy (g-f) ≤ 2 * hitLoss (blend f g t) (g-f) 2 :=
    lossLower (blend_repulsive hf hg hfg ⟨ht.1.le,ht.2.le.trans hT.2.le⟩) hh ht.1.le
      (fun x => le_add_of_nonneg_left (hf.nonneg x))
  have h := curve_from_hit hd hf hg hfg hH hm hy hT hpos.le hl
  rw [←he]
  refine (Real.le_log_iff_exp_le (div_pos (radius_pos hg) (shift_pos _ _ hy.1))).mpr ?_
  rw [le_div_iff₀ (shift_pos _ _ hy.1)]
  refine le_trans (le_of_eq ?_) h
  change Real.exp _ * (y * Real.exp _) = y * Real.exp _ * Real.exp _
  rw [mul_left_comm,←Real.exp_add,mul_assoc y,← Real.exp_add]
  congr 2
  unfold z
  ring

/-- No positive addition of a fixed mass attains the infimal radius. -/
theorem unattained {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g)
    {H : ℝ} (hH : 0 < H) (hm : mass g - mass f = H) :
    limitingRadius f H < radius g := by
  obtain ⟨y,hy,he,_⟩ := criticalPoint hd hf hH
  have h := energyGap hd hf hg hfg hH hm (T := 1/2) (by constructor <;> norm_num) hy he
  have hi : 0 < limitingRadius f H := (shift_pos _ _ hy.1).trans_eq he
  have ha := shift_pos f (1/2*H) hy.1
  have hb := energyPos (added_repulsive hf hg hfg hH hm).1
  have hp : 0 < Real.log (radius g / limitingRadius f H) := lt_of_lt_of_le (by
    have h0 : (0:ℝ) < 1 - 1/2 := by norm_num
    positivity) h
  exact (one_lt_div hi).mp ((Real.log_pos_iff (div_pos (radius_pos hg) hi).le).mp hp)

lemma energyNecessary {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) (g : ℕ → Space d → ℝ) (hg : ∀ j, Repulsive (g j))
    (hle : ∀ j, f ≤ g j) (hm : ∀ j, mass (g j) - mass f = H)
    (h : Tendsto (fun j => radius (g j)) atTop (𝓝 (limitingRadius f H))) :
    Tendsto (fun j => energy (g j - f)) atTop (𝓝 0) := by
  obtain ⟨y,hy,he,_⟩ := criticalPoint hd hf hH
  have hi : 0 < limitingRadius f H := (shift_pos _ _ hy.1).trans_eq he
  let T : ℝ := 1/2
  have ht : T ∈ Set.Ioo (0:ℝ) 1 := by unfold T; constructor <;> norm_num
  let a := (1-T) * H * T^4 * shiftedPoint f (T*H) y ^4 / 4
  have ha : 0 < a := by
    have ha := shift_pos f (T*H) hy.1
    have hb := ht.1
    have hc := sub_pos.mpr ht.2
    unfold a
    positivity
  have hu := ((h.div_const (limitingRadius f H)).log (div_pos hi hi).ne').div_const a
  rw [div_self hi.ne',Real.log_one,zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun j =>
    (energyPos (added_repulsive hf (hg j) (hle j) hH (hm j)).1).le) (fun j => ?_)
  rw [le_div_iff₀ ha]
  exact (le_of_eq (by unfold a; ring)).trans (energyGap hd hf (hg j) (hle j) hH (hm j) ht hy he)

end
end MayerRatios
