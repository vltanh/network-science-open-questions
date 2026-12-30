module

public import MayerRatios.ShoreTranslateEnergy

@[expose] public section

namespace MayerRatios.Shore.Translation

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)}

private lemma two_steps (hf : Repulsive f) (hv : 0 < volume.real A) (u v : Space d) :
    f u * f (v-u) * fraction A v ≤
      f u * fraction A u + f (v-u) * fraction A (v-u) := by
  have h := triangle hv u (v-u)
  rw [add_sub_cancel] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (hf.nonneg _) (hf.nonneg _))).trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hf.nonneg _) (hf.le_one _))
      (nonneg _ _))
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hf.nonneg _) (hf.le_one _))
      (nonneg _ _))

lemma overlap_bound (hf : Repulsive f) (ha : MeasurableSet A) (hv : 0 < volume.real A)
    (v : Space d) :
    Away.overlap f (-v) * mass f * fraction A v ≤
      2 * (crossing f A Aᶜ / volume.real A) := by
  have hi := weighted_int hf ha hv
  have ho : Integrable (fun u => f u * f (v-u)) :=
    hf.integrable.mono_nonneg
      (hf.meas.mul (hf.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _))
      (Eventually.of_forall fun _ => mul_le_of_le_one_right (hf.nonneg _) (hf.le_one _))
  have hh := integral_mono (g := fun u => f u * fraction A u + f (v-u) * fraction A (v-u))
    (ho.mul_const (fraction A v)) (hi.add (hi.comp_sub_left v))
    (fun u => two_steps hf hv u v)
  rw [integral_add hi (hi.comp_sub_left v),
    integral_sub_left_eq_self (fun u => f u * fraction A u) volume v,integral_mul_const,energy hf ha hv,← two_mul] at hh
  have he (u : Space d) : f (u + -v) = f (v-u) := by
    rw [show u + -v = -(v-u) by abel,hf.even]
  rw [Away.overlap,div_mul_cancel₀ _ (show 0 < mass f from hf.pos).ne']
  simp_rw [he]
  exact hh

private lemma multiples (hv : 0 < volume.real A) (u : Space d) (m : ℕ) :
    fraction A ((m+1) • u) ≤ (m+1:ℝ) * fraction A u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    refine (triangle hv _ _).trans ?_
    linarith only [ih]

private lemma split (v : Space d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ u : Space d, ‖u‖ < ε ∧ (m+1) • u = v ∧
      (m+1:ℝ) ≤ (1+ε⁻¹)*(1+‖v‖) := by
  let m := ⌊‖v‖/ε⌋₊
  have h₁ : ‖v‖/ε < (m+1:ℝ) := Nat.lt_floor_add_one _
  have h₂ : (m:ℝ) ≤ ‖v‖/ε := Nat.floor_le (by positivity)
  refine ⟨m,((m:ℝ)+1)⁻¹ • v,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ (by positivity)]
    exact (div_lt_iff₀ hε).mp h₁
  · rw [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add,Nat.cast_one,smul_inv_smul₀ (by positivity)]
  rw [div_eq_mul_inv] at h₂
  linarith only [h₂,norm_nonneg v,inv_pos.mpr hε]

/-- Translation loss is bounded by the normalized interaction across the boundary,
with a constant growing at most linearly in the displacement. -/
lemma quantitative (hf : Repulsive f) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
      ∀ v : Space d, fraction A v ≤
        K * (1+‖v‖) * (crossing f A Aᶜ / volume.real A) := by
  obtain ⟨c,ε,hc,hε,hn⟩ := Away.overlap_near hf
  have hm : 0 < mass f := hf.pos
  refine ⟨(1+ε⁻¹) * (2/(c*mass f)),by positivity,?_⟩
  intro A ha hv v
  obtain ⟨m,u,hu,hv',hle⟩ := split v hε
  have hu' : c ≤ Away.overlap f (-u) := hn _ (by simpa using hu)
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hm.le)
    (nonneg A u)).trans (overlap_bound hf ha hv u)
  have ht : fraction A u ≤ 2/(c*mass f) * (crossing f A Aᶜ / volume.real A) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (fraction A u)]
    exact h
  calc
    fraction A v ≤ (m+1:ℝ) * fraction A u := hv' ▸ multiples hv u m
    _ ≤ (1+ε⁻¹)*(1+‖v‖) * (2/(c*mass f) * (crossing f A Aᶜ / volume.real A)) :=
      mul_le_mul hle ht (nonneg _ _) (by positivity)
    _ = _ := by ring

lemma from_energy {A : ℕ → Set (Space d)} (hf : Repulsive f)
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (he : Tendsto (fun n => crossing f (A n) (A n)ᶜ / volume.real (A n)) atTop (𝓝 0)) :
    folner A := by
  obtain ⟨K,_,hb⟩ := quantitative hf
  intro v
  have ht := he.const_mul (K * (1+‖v‖))
  rw [mul_zero] at ht
  exact squeeze_zero (fun n => nonneg (A n) v) (fun n => hb (A n) (ha n) (hv n) v) ht

lemma from_translations {A : ℕ → Set (Space d)} (hf : Repulsive f)
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) (he : folner A) :
    Tendsto (fun n => crossing f (A n) (A n)ᶜ / volume.real (A n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ u, f u * fraction (A n) u) atTop
      (𝓝 (∫ _ : Space d, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (weighted_int hf (ha n) (hv n)).aestronglyMeasurable) hf.integrable
      (fun n => Eventually.of_forall (weighted_bound hf (hv n))) ?_
    refine Eventually.of_forall fun u => ?_
    have h := (he u).const_mul (f u)
    rw [mul_zero] at h
    exact h
  rw [integral_zero] at ht
  exact ht.congr fun n => energy hf (ha n) (hv n)

end
end MayerRatios.Shore.Translation

namespace MayerRatios.Shore

open Filter Topology MeasureTheory Translation

/-- A fixed interaction detects the Følner condition by the energy across a cut. -/
theorem crossingCriterion {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    Tendsto (fun n => crossing f (A n) (A n)ᶜ / volume.real (A n)) atTop (𝓝 0) ↔ folner A := by
  exact ⟨from_energy hf ha hv,from_translations hf ha hv⟩

end MayerRatios.Shore
