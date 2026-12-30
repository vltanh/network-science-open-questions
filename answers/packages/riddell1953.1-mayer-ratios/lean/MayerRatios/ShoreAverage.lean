module

public import MayerRatios.ShoreAverageDensity

@[expose] public section

namespace MayerRatios.Shore.Averaging

open Filter Topology MeasureTheory Physical
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A B D E : Set (Space d)}

variable {H : ℕ → Space d → ℝ} {z k P t : ℝ} {h : Space d → ℝ}

lemma Means.complement (hH : Means H z P) :
    Means (fun N x => z - H N x) z (z - P) := by
  refine ⟨fun N => measurable_const.sub (hH.meas N),
    fun N x => ⟨sub_nonneg.mpr (hH.range N x).2,sub_le_self _ (hH.range N x).1⟩,?_⟩
  refine ((tendsto_const_nhds (x := z)).sub hH.limit).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hi := integrable_on (hH.meas N) (hH.range N) (Box.cubeFinite d N)
  rw [integral_sub (integrableOn_const (Box.cubeFinite d N)) hi,
    setIntegral_const,smul_eq_mul,Box.cubeVolume,sub_div,mul_comm _ z,
    mul_div_assoc,div_self (by positivity : (N:ℝ)^d ≠ 0),mul_one]

lemma Means.plus_potential (hH : Means H z P) (hf : Repulsive f) (hk : 0 ≤ k) :
    Means (fun N x => H N x + k * potential f (cube d N) x)
      (z + k * mass f) (P + k * mass f) := by
  refine ⟨fun N => (hH.meas N).add (measurable_const.mul (potential_meas hf _)),
    fun N x => ?_,?_⟩
  · obtain ⟨hl,hu⟩ := potential_range hf (cube d N) x
    exact ⟨add_nonneg (hH.range N x).1 (mul_nonneg hk hl),
      add_le_add (hH.range N x).2 (mul_le_mul_of_nonneg_left hu hk)⟩
  refine (hH.limit.add ((mean_interaction hf).const_mul k)).congr fun N => ?_
  have hi := integrable_on (hH.meas N) (hH.range N) (Box.cubeFinite d N)
  have hp := potential_int hf (cube d N) (Box.cubeFinite d N)
  rw [integral_add hi (hp.const_mul k),integral_const_mul,add_div,mul_div_assoc]
  rfl

lemma lower_clip (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hd : MeasurableSet D) (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ z)
    (hk : 0 ≤ k) (a : Space d)
    (hl : ∀ B : Set (Space d), MeasurableSet B → B ⊆ D →
      k * crossing f B (D \ B) ≤ logPartition f B t - ∫ x in B, h x) :
    (∫ x in shift A a ∩ D, h x + k * potential f D x) ≤
      logPartition f A t + k * crossing f A A := by
  let B := shift A a ∩ D
  have hd' : B ⊆ D := Set.inter_subset_right
  have hs : B ⊆ shift A a := Set.inter_subset_left
  have hm' : MeasurableSet B := (shift_meas ha a).inter hd
  have hv' := measure_ne_top_of_subset hs (shift_finite hv a)
  have hlow := hl B hm' hd'
  rw [crossing_split hf hm' hv' hd'] at hlow
  have h₁ := log_mono hf hm' (shift_meas ha a) hv' (shift_finite hv a) hs t
  rw [shifted] at h₁
  have h₂ := crossing_mono hf hs hs (shift_finite hv a)
  rw [crossing_shift _ ha ha] at h₂
  rw [integral_add (integrable_on hm hb hv') ((potential_int hf D hv').const_mul k),
    integral_const_mul]
  change (∫ x in B, h x) + k * crossing f B D ≤ _
  linarith only [hlow,h₁,mul_le_mul_of_nonneg_left h₂ hk]

lemma upper_clip (hf : Repulsive f) (ha : MeasurableSet A) (hv : volume A ≠ ⊤)
    (hd : MeasurableSet D) (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ Real.exp t)
    (hk : 0 ≤ k) (a : Space d)
    (hu : ∀ B : Set (Space d), MeasurableSet B → B ⊆ D →
      logPartition f B t - (∫ x in B, h x) ≤ k * crossing f B (D \ B)) :
    (∫ x in shift A a ∩ D, Real.exp t - h x) ≤
      volume.real A * Real.exp t - logPartition f A t + k * crossing f A Aᶜ := by
  let B := shift A a ∩ D
  have hd' : B ⊆ D := Set.inter_subset_right
  have hs : B ⊆ shift A a := Set.inter_subset_left
  have hm' : MeasurableSet B := (shift_meas ha a).inter hd
  have hv' := measure_ne_top_of_subset hs (shift_finite hv a)
  have h₁ := clip_loss hf (shift_meas ha a) (shift_finite hv a) hm' hs t
  rw [shifted,shift_volume] at h₁
  have he : D \ B ⊆ shift Aᶜ a := fun _ hx ha' => hx.2 ⟨ha',hx.1⟩
  have h₂ := crossing_mono hf hs he (shift_finite hv a)
  rw [crossing_shift _ ha ha.compl] at h₂
  rw [integral_sub (integrableOn_const hv') (integrable_on hm hb hv'),
    setIntegral_const,smul_eq_mul]
  change volume.real B * _ - (∫ x in B, h x) ≤ _
  linarith only [hu B hm' hd',h₁,mul_le_mul_of_nonneg_left h₂ hk]

end
end MayerRatios.Shore.Averaging

namespace MayerRatios.Shore

open Filter Topology MeasureTheory Averaging

/-- From a common bounded density on each cube to the bulk comparison. -/
theorem averageBoundary {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ)
    (hh : ∀ N : ℕ, ∃ h : Space d → ℝ, Measurable h ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ Real.exp t) ∧
      (∫ x in cube d N, h x) = logPartition f (cube d N) t ∧
      ∀ A : Set (Space d), MeasurableSet A → A ⊆ cube d N →
        let z := Real.exp t
        let J := crossing f A (cube d N \ A)
        let D := logPartition f A t - ∫ x in A, h x
        z^2 / 2 * Real.exp (-2*z*mass f) * J ≤ D ∧ D ≤ z^2 * J)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) :
    let z := Real.exp t
    let D := logPartition f A t - volume.real A * physicalPressure f t
    z^2 / 2 * Real.exp (-2*z*mass f) * crossing f A Aᶜ ≤ D ∧ D ≤ z^2 * crossing f A Aᶜ := by
  intro z D
  choose H hm hb he hc using hh
  have hH : Means H z (physicalPressure f t) := by
    refine ⟨hm,hb,?_⟩
    simp_rw [he]
    exact (thermodynamic hd hf).1 t
  have hz : 0 < z := Real.exp_pos t
  let k := z^2 / 2 * Real.exp (-2*z*mass f)
  have hk : 0 ≤ k := by unfold k; positivity
  constructor
  · have hl : volume.real A * (physicalPressure f t + k * mass f) ≤
        logPartition f A t + k * crossing f A A := by
      refine (hH.plus_potential hf hk).bulk_le ha hv fun N a => ?_
      exact lower_clip (D := cube d N) hf ha hv measurableSet_Icc (hm N) (hb N)
        hk a (fun B hB hs => (hc N B hB hs).1)
    change k * crossing f A Aᶜ ≤ logPartition f A t - volume.real A * physicalPressure f t
    linarith only [hl,congrArg (fun x => k * x) (crossing_total hf ha hv)]
  have hu : volume.real A * (z - physicalPressure f t) ≤
      volume.real A * z - logPartition f A t + z^2 * crossing f A Aᶜ := by
    refine hH.complement.bulk_le ha hv fun N a => ?_
    exact upper_clip (D := cube d N) hf ha hv measurableSet_Icc (hm N) (hb N)
      (sq_nonneg z) a (fun B hB hs => (hc N B hB hs).2)
  unfold D
  linarith only [hu]

end MayerRatios.Shore
