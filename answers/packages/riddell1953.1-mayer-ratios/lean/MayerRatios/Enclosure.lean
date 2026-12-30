module

public import MayerRatios.EnclosureRegion
public import MayerRatios.EnclosureExact
public import MayerRatios.EnclosureWeights

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Enclosure Shore

/-- Pay for exterior volume only where that is cheaper than the interaction. -/
theorem clippedPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) (t : ℝ) :
    logPartition f A t - volume.real A * physicalPressure f t ≤
      ∫ y in Aᶜ, min (physicalPressure f t) ((Real.exp t)^2 * ∫ x in A, f (x-y)) := by
  refine Shore.clippedPressure hf ha hv t fun B hb hv' hs => ?_
  have hj : 0 ≤ crossing f B Bᶜ :=
    integral_nonneg fun _ => integral_nonneg fun _ => hf.nonneg _
  have h := guardPressure hd hf ha hb hv' hs t
  dsimp only at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

/-- Count law and entropy between free inner and outer hard-sphere regions. -/
theorem enclosedCounts {γ : ℝ} (hp : Tendsto Packing.excess atTop (𝓝 γ))
    {A D B : ℕ → Set (Space 3)} (ha : ∀ j, MeasurableSet (A j))
    (hd : ∀ j, MeasurableSet (D j)) (hb : ∀ j, MeasurableSet (B j)) (hv : ∀ j, volume (B j) ≠ ⊤)
    (hs : ∀ j, A j ⊆ D j ∧ D j ⊆ B j)
    (hn : ∀ j, ∀ x ∈ D j, ∀ y ∉ B j, hardCore (x-y) = 0)
    {Q : ℕ → ℕ → ℝ} (hQ : ∀ j n, gasCoeff hardCore (A j) n ≤ Q j n ∧
      Q j n ≤ gasCoeff hardCore (D j) n)
    (hdel : ∀ j n : ℕ, (n+1:ℝ)*Q j (n+1) ≤ volume.real (D j) * Q j n)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hV : Tendsto (fun j => volume.real (D j)) atTop atTop)
    (hw : Tendsto (fun j => t j * (volume.real (B j)-volume.real (A j)) /
      volume.real (D j)) atTop (𝓝 0)) :
    let a := fun j => closeDensity * volume.real (D j)
    Counts.largeDeviations Q a t ∧ ∀ (N : ℕ → ℕ) (y : ℝ), 0 < y →
      Tendsto (fun j => Counts.shortfall (a j) (t j) (N j)) atTop (𝓝 y) →
      (∀ᶠ j in atTop, 0 < Q j (N j)) ∧
      Tendsto (fun j => Real.log (Q j (N j) * Real.exp (t j) ^ (N j) /
        Counts.grand (Q j) (t j)) / a j) atTop (𝓝 (-Counts.cost y)) ∧
      Tendsto (fun j => Real.log (Q j (N j)) / N j - 3 * Real.log (a j / N j - 1))
        atTop (𝓝 (γ - 3*Real.log 3)) := by
  intro a
  have hB (j) : Region (B j) := ⟨hb j,hv j⟩
  have hD (j) := (hB j).subset (hd j) (hs j).2
  have hA (j) := (hD j).subset (ha j) (hs j).1
  have he := regionProfile hp hA hD hB hs hn hQ ht hV hw
  have hi : Tendsto a atTop atTop := hV.const_mul_atTop close_pos
  have hq (j) := partitionWeights (hA j) (hD j) (hQ j)
  have h₁ (j) := (hq j).nonneg
  have h₀ (j) := (hq j).pos
  have hl := countDeviations h₁ h₀ (fun j => (hq j).summable) hi ht he
  refine ⟨hl,fun N y hy hy' => ?_⟩
  have hdel' : ∀ᶠ j in atTop, ∀ n : ℕ, (n+1:ℝ)*Q j (n+1) ≤ closeDensity⁻¹*a j*Q j n := by
    refine Eventually.of_forall fun j n => ?_
    rw [show closeDensity⁻¹ * a j = volume.real (D j) by
      exact inv_mul_cancel_left₀ close_pos.ne' _]
    exact hdel j n
  obtain ⟨hz,hc⟩ := exactCounts h₁ h₀ hi ht (inv_pos.mpr close_pos) hdel' hl hy hy'
  exact ⟨hz,hc,Counts.entropyFromCount hq hi ht he hy hy' hz hc⟩

end
end MayerRatios
