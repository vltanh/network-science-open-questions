module

public import MayerRatios.SurfaceTiling

@[expose] public section

namespace MayerRatios

open Packing Filter Topology Surface

/-- Separated copies of a free cube give the thermodynamic surface bound. -/
theorem cubeSurface (L : ℕ) (hL : 0 < L) (t : ℝ) :
    let p := physicalPressure hardCore t
    p ≤ boxPressure hardCore L t ∧
      boxPressure hardCore L t ≤ (1 + 1 / (L:ℝ))^3 * p := by
  constructor
  · refine csInf_le ?_ ⟨L,hL,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨N,_,rfl⟩
    exact (Physical.on_cubes sphereRepulsive N t).1
  have hm : Tendsto (fun m : ℕ => m*(L+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (Nat.succ_pos L)) tendsto_id
  have hp := ((thermodynamic (by decide) sphereRepulsive).1 t).comp hm
  apply ge_of_tendsto (hp.const_mul ((1 + 1 / (L:ℝ))^3))
  filter_upwards [eventually_gt_atTop 0] with m h
  exact finite_bound L m hL h t

namespace Surface

lemma cubic_bound (L : ℕ) (hL : 0 < L) : (1 + 1 / (L:ℝ))^3 ≤ 1 + 7 / (L:ℝ) := by
  have h : 1 / (L:ℝ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (by exact_mod_cast hL : (1:ℝ) ≤ L) |>.trans_eq (by simp)
  have h₁ : 0 ≤ 1 / (L:ℝ) := by positivity
  have h₂ : 0 ≤ 1 / (L:ℝ) * (1 - 1 / (L:ℝ)) * (4 + 1 / (L:ℝ)) :=
    mul_nonneg (mul_nonneg h₁ (sub_nonneg.mpr h)) (by positivity)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

lemma excess_bounds (L : ℕ) (hL : 0 < L) (t γ : ℝ) (ht : 1 ≤ t) (hg : excess t ≤ γ + 1) :
    let e := logPartition hardCore (cube 3 L) t / Counts.speed L - t + 3 * Real.log t + 3
    excess t ≤ e ∧ e ≤ excess t + 7 * (t / L + (γ + 1) / L) := by
  have hd : 0 < closeDensity := by unfold closeDensity; positivity
  have he : logPartition hardCore (cube 3 L) t / Counts.speed L =
      boxPressure hardCore L t / closeDensity := by
    rw [Counts.speed,boxPressure,div_div,mul_comm closeDensity]
  have ⟨h₁,h₂⟩ := cubeSurface L hL t
  have h₀ := (thermodynamic (by decide) sphereRepulsive).2.1 t |>.1
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (cubic_bound L hL) h₀)
  have h₄ : physicalPressure hardCore t / closeDensity ≤ t + (γ + 1) := by
    unfold excess at hg
    linarith only [hg,Real.log_nonneg ht]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 7 / (L:ℝ) by positivity)
  dsimp only
  rw [he,excess]
  constructor
  · linarith only [div_le_div_of_nonneg_right h₁ hd.le]
  have h₆ := div_le_div_of_nonneg_right h₃ hd.le
  simp only [div_eq_mul_inv] at h₅ h₆ ⊢
  linarith only [h₅,h₆]

end Surface

/-- The pressure correction for growing free cubes when activity also varies. -/
theorem cubeExcess {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun j => t j / (L j:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => logPartition hardCore (cube 3 (L j)) (t j) / Counts.speed (L j)
      - t j + 3 * Real.log (t j) + 3) atTop (𝓝 γ) := by
  have hb := hp.comp ht
  have hq : Tendsto (fun j => excess (t j) + 7 * (t j / (L j:ℝ) + (γ+1) / (L j:ℝ)))
      atTop (𝓝 γ) := by
    simpa using hb.add ((hs.add
      ((tendsto_natCast_atTop_atTop.comp hL).const_div_atTop (γ+1))).const_mul 7)
  have h : ∀ᶠ j in atTop, 0 < L j ∧ 1 ≤ t j ∧ excess (t j) ≤ γ + 1 :=
    (hL.eventually (eventually_gt_atTop 0)).and
      ((ht.eventually (eventually_ge_atTop 1)).and (hb.eventually
        (ge_mem_nhds (show γ < γ + 1 by linarith))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hq
    (h.mono fun j hj => (excess_bounds _ hj.1 _ _ hj.2.1 hj.2.2).1)
    (h.mono fun j hj => (excess_bounds _ hj.1 _ _ hj.2.1 hj.2.2).2)

end MayerRatios
