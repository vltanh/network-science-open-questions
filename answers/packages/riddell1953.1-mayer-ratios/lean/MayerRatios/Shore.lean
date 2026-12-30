module

public import MayerRatios.ShoreMarked
public import MayerRatios.ShoreAverage
public import MayerRatios.ShoreTranslate
public import MayerRatios.ShoreFolner

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Shore

/-- All positive activities admit a two-sided estimate in terms of boundary interaction. -/
theorem freeBoundary {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) (t : ℝ) :
    let z := Real.exp t
    let D := logPartition f A t - volume.real A * physicalPressure f t
    z^2 / 2 * Real.exp (-2*z*mass f) * crossing f A Aᶜ ≤ D ∧
      D ≤ z^2 * crossing f A Aᶜ := by
  refine averageBoundary hd hf t ?_ ha hv
  intro N
  have hD : Region (cube d N) := ⟨measurableSet_Icc, Box.cubeFinite d N⟩
  have hz := Real.exp_pos t
  have hh := traceFull hf (cube d N)
  refine ⟨allocated f (cube d N) (cube d N) (avail f) (Real.exp t),
    hh.allocated_meas hf hD hD hz.le, allocated_range hf hD hz.le, ?_, ?_⟩
  · exact (hh.account hf hD hD (Set.Subset.rfl) hz).trans (logZ _ _ t)
  intro B hb hs
  have hb' := hD.subset hb hs
  rw [← logZ f B t]
  exact ⟨lower_allocation hf hD hb' hs hz, upper_allocation hf hD hb' hs hz⟩

namespace Shore

variable {d : ℕ} {f : Space d → ℝ} {A : ℕ → Set (Space d)}

lemma normalized_bounds (hd : 0 < d) (hf : Repulsive f)
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) (t : ℝ) (n : ℕ) :
    let z := Real.exp t
    let h := crossing f (A n) (A n)ᶜ / volume.real (A n)
    let e := logPartition f (A n) t / volume.real (A n) - physicalPressure f t
    z^2 / 2 * Real.exp (-2*z*mass f) * h ≤ e ∧ e ≤ z^2 * h := by
  have hn : volume (A n) ≠ ⊤ := by
    intro h
    exact (hv n).ne' (by simp [Measure.real,h])
  have h := freeBoundary hd hf (ha n) hn t
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc,
    show logPartition f (A n) t / volume.real (A n) - physicalPressure f t =
      (logPartition f (A n) t - volume.real (A n)*physicalPressure f t) / volume.real (A n) by
      rw [sub_div,mul_div_cancel_left₀ _ (hv n).ne']]
  exact ⟨div_le_div_of_nonneg_right h.1 (hv n).le,div_le_div_of_nonneg_right h.2 (hv n).le⟩

lemma detect (hd : 0 < d) (hf : Repulsive f)
    (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) (t : ℝ)
    (hp : Tendsto (fun n => logPartition f (A n) t / volume.real (A n))
      atTop (𝓝 (physicalPressure f t))) : folner A := by
  let z := Real.exp t
  let b := z^2/2 * Real.exp (-2*z*mass f)
  have hb : 0 < b := by unfold b z; positivity
  have he := (hp.sub_const (physicalPressure f t)).div_const b
  rw [sub_self,zero_div] at he
  refine (crossingCriterion hf ha hv).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_)
  · intro n
    exact div_nonneg (integral_nonneg fun x => integral_nonneg fun y => hf.nonneg _) (hv n).le
  intro n
  rw [le_div_iff₀ hb,mul_comm]
  exact (normalized_bounds hd hf ha hv t n).1

end Shore

/-- Pressure convergence at a single activity is equivalent to translation invariance
in the limit. The normalized logarithms then converge uniformly throughout the disk. -/
theorem boundaryCriterion {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n)) :
    let p := fun n t => logPartition f (A n) t / volume.real (A n)
    let P := fun z : ℂ => ∑' n, (graphMayer f n : ℂ) * z^n
    ((∃ t : ℝ, Tendsto (fun n => p n t) atTop (𝓝 (physicalPressure f t))) ↔ folner A) ∧
    (folner A ↔ ((∀ M : ℝ, TendstoUniformlyOn p (physicalPressure f) atTop (Set.Iic M)) ∧
      TendstoUniformlyOn (fun n z => clusterSum f (A n) z / (volume.real (A n) : ℂ))
        P atTop {z : ℂ | ‖z‖ ≤ radius f})) := by
  intro p P
  have h (hA : folner A) (M : ℝ) :
      TendstoUniformlyOn p (physicalPressure f) atTop (Set.Iic M) := by
    have hq := ((crossingCriterion hf ha hv).mpr hA).const_mul (Real.exp M ^ 2)
    rw [mul_zero] at hq
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hq.eventually (gt_mem_nhds hε)] with n hn
    intro t ht
    have he := normalized_bounds hd hf ha hv t n
    have hb : 0 ≤ crossing f (A n) (A n)ᶜ / volume.real (A n) :=
      div_nonneg (integral_nonneg fun x => integral_nonneg fun y => hf.nonneg _) (hv n).le
    have hz : 0 ≤ Real.exp t ^ 2 / 2 * Real.exp (-2*Real.exp t * mass f) := by positivity
    rw [dist_comm,Real.dist_eq,abs_of_nonneg ((mul_nonneg hz hb).trans he.1)]
    exact lt_of_le_of_lt (he.2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos t).le
        (Real.exp_le_exp.mpr ht) 2) hb)) hn
  refine ⟨⟨fun ⟨t,ht⟩ => detect hd hf ha hv t ht, ?_⟩,
    ⟨fun hA => ⟨h hA,folnerDisk hd hf ha hv hA⟩, fun hu => ?_⟩⟩
  · exact fun hA => ⟨0,(h hA 0).tendsto_at le_rfl⟩
  exact detect hd hf ha hv 0 ((hu.1 0).tendsto_at le_rfl)

end
end MayerRatios
