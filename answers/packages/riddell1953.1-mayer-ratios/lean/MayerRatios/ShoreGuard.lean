module

public import MayerRatios.Shore

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Physical Averaging

variable {d : ℕ} {f : Space d → ℝ} {A B D : Set (Space d)} {t : ℝ}

lemma guard_symm (hf : Repulsive f) (ha : Region A) (hb : Region B) :
    crossing f A B = crossing f B A := by
  have := ha.restrict
  have := hb.restrict
  have hi : Integrable (Function.uncurry (fun x y => f (x-y)))
      ((volume.restrict A).prod (volume.restrict B)) :=
    meas_int_finite (hf.meas.comp (measurable_fst.sub measurable_snd))
      (M := 1) (fun x => (abs_of_nonneg (hf.nonneg _)).le.trans (hf.le_one _))
  rw [crossing, crossing, integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun x =>
    integral_congr_ae (Eventually.of_forall fun y => ?_))
  exact (congrArg f (neg_sub x y).symm).trans (hf.even _)

/-- Charge the logarithm on A to the density on the larger set B and the
interactions reaching the exterior of B. -/
lemma guard_charge (hf : Repulsive f) (ha : Region A) (hb : Region B) (hd : Region D)
    (hs : A ⊆ B) (hu : B ⊆ D) (t : ℝ) :
    let z := Real.exp t
    let l := z^2/2 * Real.exp (-2*z*mass f)
    logPartition f A t + l * crossing f B (D \ B) ≤
      (∫ x in B, allocated f D D (avail f) z x) + z^2 * crossing f A (D \ B) := by
  have he := hd.diff hb.meas
  have hz := Real.exp_pos t
  have hc : A ∪ (D \ B) ⊆ D := Set.union_subset (hs.trans hu) Set.sdiff_subset
  have hm := hd.subset (ha.meas.union he.meas) hc
  have hm' := log_mono hf hm.meas hd.meas hm.fin hd.fin hc t
  have hj := join_bound hf ha hm Set.subset_union_left hz.le
  have h₁ : (A ∪ (D \ B)) \ A = D \ B := by grind
  have h₂ : D \ (D \ B) = B := by grind
  rw [h₁,logZ,logZ,logZ] at hj
  have hl := lower_allocation hf hd he Set.sdiff_subset hz
  have hw := traceFull hf D
  have ha' := (hw.account hf hd hd Set.Subset.rfl hz).trans (logZ _ _ t)
  have hi := hw.allocated_int hf hd hd hz.le hd
  rw [h₂,guard_symm hf he hb,logZ,setIntegral_sdiff hb.meas hi hu,ha'] at hl
  dsimp only
  linarith only [hj, hm', hl]

lemma guard_loss (ha : Region A) (hb : Region B) (hd : Region D) (hs : A ⊆ B) :
    volume.real A - volume.real (A ∩ D) ≤ volume.real B - volume.real (B ∩ D) := by
  rw [← measureReal_sdiff Set.inter_subset_left (ha.meas.inter hd.meas) ha.fin,
    ← measureReal_sdiff Set.inter_subset_left (hb.meas.inter hd.meas) hb.fin]
  exact measureReal_mono (by grind) (measure_ne_top_of_subset Set.sdiff_subset hb.fin)

/-- Translate the test sets and charge the part cut off by the cube at the
ideal gas rate. -/
lemma guard_move (hf : Repulsive f) (ha : Region A) (hb : Region B) (hd : Region D)
    (hs : A ⊆ B) (t : ℝ) (u : Space d) :
    let z := Real.exp t
    let l := z^2/2 * Real.exp (-2*z*mass f)
    (∫ x in shift B u ∩ D, z - allocated f D D (avail f) z x + l * potential f D x) ≤
      volume.real B * z - logPartition f A t + l * crossing f B B +
        z^2 * crossing f A Bᶜ := by
  intro z l
  have hza : Region (shift A u) := ⟨shift_meas ha.meas u,shift_finite ha.fin u⟩
  have hzb : Region (shift B u) := ⟨shift_meas hb.meas u,shift_finite hb.fin u⟩
  have hs' : shift A u ⊆ shift B u := Set.preimage_mono hs
  have hv := guard_loss hza hzb hd hs'
  rw [shift_volume,shift_volume] at hv
  have hA := hd.subset (hza.meas.inter hd.meas) Set.inter_subset_right
  have hB := hd.subset (hzb.meas.inter hd.meas) Set.inter_subset_right
  have hh := guard_charge hf hA hB hd (Set.inter_subset_inter hs' Set.Subset.rfl)
    Set.inter_subset_right t
  dsimp only at hh
  rw [crossing_split hf hB.meas hB.fin Set.inter_subset_right] at hh
  have hs₁ : shift A u ∩ D ⊆ shift A u := Set.inter_subset_left
  have hs₂ : shift B u ∩ D ⊆ shift B u := Set.inter_subset_left
  have hz := Real.exp_pos t
  have h₀ := clip_loss hf hza.meas hza.fin hA.meas hs₁ t
  rw [shifted,shift_volume] at h₀
  have he : D \ (shift B u ∩ D) ⊆ shift Bᶜ u := fun _ hx h => hx.2 ⟨h,hx.1⟩
  have h₁ := crossing_mono hf hs₁ he hza.fin
  rw [crossing_shift _ ha.meas hb.meas.compl] at h₁
  have h₂ := crossing_mono hf hs₂ hs₂ hzb.fin
  rw [crossing_shift _ hb.meas hb.meas] at h₂
  have hi := (traceFull hf D).allocated_int hf hd hd hz.le hB
  have hc : IntegrableOn (fun _ => z) (shift B u ∩ D) := integrableOn_const hB.fin
  have hdif : IntegrableOn (fun x => z - allocated f D D (avail f) z x) (shift B u ∩ D) :=
    hc.sub hi
  rw [integral_add hdif ((potential_int hf D hB.fin).const_mul l),
    integral_sub hc hi,setIntegral_const,smul_eq_mul,integral_const_mul]
  change volume.real (shift B u ∩ D) * z - _ + l * crossing f (shift B u ∩ D) D ≤ _
  have hl : 0 ≤ l := by unfold l z; positivity
  unfold l z at *
  linarith only [hh,h₀,mul_le_mul_of_nonneg_left hv hz.le,mul_le_mul_of_nonneg_left h₁
    (sq_nonneg (Real.exp t)),mul_le_mul_of_nonneg_left h₂ hl]

lemma guard_averages (hd : 0 < d) (hf : Repulsive f) (t : ℝ) :
    Means (fun N => allocated f (cube d N) (cube d N) (avail f) (Real.exp t))
      (Real.exp t) (physicalPressure f t) := by
  have hD (N : ℕ) : Region (cube d N) := ⟨measurableSet_Icc, Box.cubeFinite d N⟩
  have hz := Real.exp_pos t
  have hh (N : ℕ) := traceFull hf (cube d N)
  refine ⟨fun n => (hh n).allocated_meas hf (hD n) (hD n) hz.le,
    fun n => allocated_range hf (hD n) hz.le,?_⟩
  refine ((thermodynamic hd hf).1 t).congr fun n => ?_
  rw [(hh n).account hf (hD n) (hD n) Set.Subset.rfl hz,logZ]
  rfl

end
end MayerRatios.Shore

namespace MayerRatios

open Filter Topology MeasureTheory Shore Averaging
open scoped Classical
noncomputable section

/-- Enlarging the region trades volume against residual boundary interaction. -/
theorem guardPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A B : Set (Space d)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hv : volume B ≠ ⊤) (hs : A ⊆ B) (t : ℝ) :
    let z := Real.exp t
    logPartition f A t + z^2/2 * Real.exp (-2*z*mass f) * crossing f B Bᶜ ≤
      volume.real B * physicalPressure f t + z^2 * crossing f A Bᶜ := by
  intro z
  let l := z^2/2 * Real.exp (-2*z*mass f)
  have hl : 0 ≤ l := by unfold l z; positivity
  have hB : Region B := ⟨hb,hv⟩
  have hh := (guard_averages hd hf t).complement.plus_potential hf hl
  have hp : volume.real B * (z - physicalPressure f t + l * mass f) ≤
      volume.real B * z - logPartition f A t + l * crossing f B B +
        z^2 * crossing f A Bᶜ := by
    refine hh.bulk_le hb hv fun N u => ?_
    exact guard_move hf (hB.subset ha hs) hB ⟨measurableSet_Icc,Box.cubeFinite d N⟩ hs t u
  change logPartition f A t + l * crossing f B Bᶜ ≤ _
  linarith only [hp,congrArg (fun x => l * x) (crossing_total hf hb hv)]

end
end MayerRatios
