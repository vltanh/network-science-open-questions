module

public import MayerRatios.ShoreGuard
public import MayerRatios.EnclosureEntropy
public import MayerRatios.EnclosureClip
public import MayerRatios.Sphere

@[expose] public section

namespace MayerRatios.Enclosure

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Counts Packing Shore

variable {A D B : Set (Space 3)} {q : ℕ → ℝ}

lemma partitionWeights (ha : Region A) (hd : Region D)
    (hQ : ∀ n, gasCoeff hardCore A n ≤ q n ∧ q n ≤ gasCoeff hardCore D n) :
    Weights q where
  nonneg n := (Canon.gas_range sphereRepulsive ha.meas ha.fin n).1.trans (hQ n).1
  pos := by
    apply lt_of_lt_of_le _ (hQ 0).1
    rw [Canon.gas_zero _ ha.meas]
    exact zero_lt_one
  summable s := Summable.of_nonneg_of_le
    (fun n => mul_nonneg ((Canon.gas_range sphereRepulsive ha.meas ha.fin n).1.trans
      (hQ n).1) (by positivity))
    (fun n => mul_le_mul_of_nonneg_right (hQ n).2 (by positivity))
    (Physical.partition_sum sphereRepulsive hd.meas hd.fin s).summable

lemma outside (hd : Region D) (hb : Region B) (hs : D ⊆ B)
    (hn : ∀ x ∈ D, ∀ y ∉ B, hardCore (x-y) = 0) (s : ℝ) :
    logPartition hardCore D s ≤ volume.real B * physicalPressure hardCore s := by
  have h₀ : crossing hardCore D Bᶜ = 0 := by
    unfold crossing
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => hn _ hx _ hy
  have h := guardPressure (by decide) sphereRepulsive hd.meas hb.meas hb.fin hs s
  have h₁ : 0 ≤ crossing hardCore B Bᶜ :=
    integral_nonneg fun _ => integral_nonneg fun _ => sphereRepulsive.nonneg _
  dsimp only at h
  rw [h₀,mul_zero,add_zero] at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

lemma sandwich (ha : Region A) (hd : Region D) (hb : Region B) (hs : D ⊆ B)
    (hn : ∀ x ∈ D, ∀ y ∉ B, hardCore (x-y) = 0)
    (hQ : ∀ n, gasCoeff hardCore A n ≤ q n ∧ q n ≤ gasCoeff hardCore D n) (s : ℝ) :
    volume.real A * physicalPressure hardCore s ≤ Real.log (grand q s) ∧
      Real.log (grand q s) ≤ volume.real B * physicalPressure hardCore s := by
  have h := partitionWeights ha hd hQ
  have h₀ := Physical.partition_sum sphereRepulsive ha.meas ha.fin s
  have h₁ := Physical.partition_sum sphereRepulsive hd.meas hd.fin s
  have h₂ : HasSum (fun n => q n * Real.exp s ^ n) (grand q s) := (h.summable s).hasSum
  constructor
  · have h₃ : 0 ≤ crossing hardCore A Aᶜ :=
      integral_nonneg fun _ => integral_nonneg fun _ => sphereRepulsive.nonneg _
    have hu := (freeBoundary (by decide) sphereRepulsive ha.meas ha.fin s).1
    have hv := (mul_nonneg (by positivity) h₃).trans hu
    refine (sub_nonneg.mp hv).trans (Real.log_le_log
      (Physical.positive sphereRepulsive ha.meas ha.fin s) ?_)
    exact hasSum_le (fun n => mul_le_mul_of_nonneg_right (hQ n).1 (by positivity)) h₀ h₂
  refine le_trans (Real.log_le_log (h.total s) ?_) (outside hd hb hs hn s)
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_right (hQ n).2 (by positivity)) h₂ h₁

lemma close_pos : 0 < closeDensity := by unfold closeDensity; positivity

lemma volume_error {α β v l p r : ℝ} (h₁ : α ≤ v) (h₂ : v ≤ β) (hv : 0 < v)
    (hp : 0 ≤ p) (hu : p / closeDensity ≤ r) (hl : α * p ≤ l) (hh : l ≤ β * p) :
    |l / (closeDensity * v) - p / closeDensity| ≤ (β-α) / v * r := by
  have hd := close_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (div_nonneg
    (sub_nonneg.mpr (h₁.trans h₂)) hv.le))
  rw [div_mul_div_comm,mul_comm v closeDensity,
    show p / closeDensity = v*p / (closeDensity*v) by field_simp,← sub_div,
    abs_div,abs_of_pos (mul_pos hd hv)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (mul_pos hd hv).le
  · linarith only [hl,mul_le_mul_of_nonneg_right h₂ hp]
  linarith only [hh,mul_le_mul_of_nonneg_right h₁ hp]

lemma regionProfile {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    {A D B : ℕ → Set (Space 3)} (ha : ∀ j, Region (A j)) (hd : ∀ j, Region (D j))
    (hb : ∀ j, Region (B j)) (hs : ∀ j, A j ⊆ D j ∧ D j ⊆ B j)
    (hn : ∀ j, ∀ x ∈ D j, ∀ y ∉ B j, hardCore (x-y) = 0)
    {Q : ℕ → ℕ → ℝ} (hQ : ∀ j n, gasCoeff hardCore (A j) n ≤ Q j n ∧
      Q j n ≤ gasCoeff hardCore (D j) n)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hV : Tendsto (fun j => volume.real (D j)) atTop atTop)
    (hw : Tendsto (fun j => t j * (volume.real (B j)-volume.real (A j)) /
      volume.real (D j)) atTop (𝓝 0)) :
    Profiles Q (fun j => closeDensity * volume.real (D j)) t γ := by
  let w j := (volume.real (B j)-volume.real (A j)) / volume.real (D j)
  have he : Tendsto (fun j => t j * w j) atTop (𝓝 0) := by
    simpa only [w,mul_div_assoc] using hw
  have hl : Tendsto w atTop (𝓝 0) := by
    have hu := he.mul ht.inv_tendsto_atTop
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    rw [Pi.inv_apply]
    field_simp
  intro c hc
  have hx := ht.const_mul_atTop hc
  have hz := hp.comp hx
  have hy : Tendsto (fun j => w j * (c*t j + (γ+1))) atTop (𝓝 0) := by
    have hu := (he.const_mul c).add (hl.mul_const (γ+1))
    rw [mul_zero,zero_mul,zero_add] at hu
    exact hu.congr fun j => by ring
  have hbound : ∀ᶠ j in atTop,
      |Real.log (grand (Q j) (c*t j)) / (closeDensity * volume.real (D j)) -
        physicalPressure hardCore (c*t j) / closeDensity| ≤ w j * (c*t j + (γ+1)) := by
    filter_upwards [hx.eventually (eventually_ge_atTop 1),
      hz.eventually (ge_mem_nhds (by linarith : γ < γ + 1)),
      hV.eventually (eventually_gt_atTop 0)] with j ht' hm hv
    obtain ⟨ha',hb'⟩ := sandwich (ha j) (hd j) (hb j) (hs j).2 (hn j) (hQ j) (c*t j)
    apply volume_error (measureReal_mono (hs j).1 (hd j).fin)
      (measureReal_mono (hs j).2 (hb j).fin) hv
      (((thermodynamic (by decide) sphereRepulsive).2.1 _).1) _ ha' hb'
    change excess (c * t j) ≤ γ + 1 at hm
    unfold excess at hm
    linarith only [hm, Real.log_nonneg ht']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hz.sub hy)
    (by simpa using hz.add hy) ?_ ?_
  · filter_upwards [hbound] with j hj
    unfold excess
    linarith only [(abs_le.mp hj).1]
  filter_upwards [hbound] with j hj
  unfold excess
  linarith only [(abs_le.mp hj).2]

end
end MayerRatios.Enclosure
