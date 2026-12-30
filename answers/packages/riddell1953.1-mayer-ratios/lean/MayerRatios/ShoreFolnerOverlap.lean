module

public import MayerRatios.Confined

@[expose] public section

namespace MayerRatios.Shore.Coverage

open Filter Topology Finset MeasureTheory Box Test
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] {D : Set (Space d)} {A : ℕ → Set (Space d)}

/-- Anchors that lose a given point under translation. -/
def lost (D : Set (Space d)) (u : Space d) := {x | x ∈ D ∧ x+u ∉ D}

lemma lost_meas (ha : MeasurableSet D) (u : Space d) : MeasurableSet (lost D u) :=
  ha.inter (ha.preimage (measurable_id.add_const u)).compl

lemma lost_int (ha : MeasurableSet D) (hv : volume D ≠ ⊤) (u : Space d) :
    Integrable ((lost D u).indicator (fun _ => (1:ℝ))) volume := by
  have hl : lost D u ⊆ D := fun _ h => h.1
  exact (integrable_indicator_iff (lost_meas ha u)).mpr
    (integrableOn_const (ne_top_of_le_ne_top hv (measure_mono hl)))

lemma pointwise (D : Set (Space d)) (x : ι → Space d) (a : Space d) :
    D.indicator (fun _ => (1:ℝ)) a ≤ inside D (translate x a) +
      ∑ j, (lost D (pinned x j)).indicator (fun _ => (1:ℝ)) a := by
  have hn (j) : 0 ≤ (lost D (pinned x j)).indicator (fun _ => (1:ℝ)) a :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases ha : a ∈ D
  · rw [Set.indicator_of_mem ha]
    by_cases hx : ∀ j, translate x a j ∈ D
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => hn j)
      exact le_of_eq (prod_eq_one fun j _ => Set.indicator_of_mem (hx j) _).symm
    obtain ⟨j,hj⟩ := not_forall.mp hx
    have hm : a ∈ lost D (pinned x j) := ⟨ha,by rw [add_comm]; exact hj⟩
    refine le_add_of_nonneg_of_le (confines _ _).1 ?_
    exact (show (1:ℝ) = (lost D (pinned x j)).indicator (fun _ => (1:ℝ)) a from
      (Set.indicator_of_mem hm (fun _ => (1:ℝ))).symm).le.trans
        (single_le_sum (fun i _ => hn i) (mem_univ j))
  rw [Set.indicator_of_notMem ha]
  exact add_nonneg (confines _ _).1 (sum_nonneg fun j _ => hn j)

/-- The total loss of overlap is at most the sum of the losses at the individual points. -/
lemma union_bound (ha : MeasurableSet D) (hv : volume D ≠ ⊤) (x : ι → Space d) :
    volume.real D ≤ overlap D x + ∑ j, volume.real (lost D (pinned x j)) := by
  have hi (j : Option ι) (_ : j ∈ univ) := lost_int ha hv (pinned x j)
  have h := integral_mono ((integrable_indicator_iff ha).mpr
    (integrableOn_const hv : IntegrableOn (fun _ => (1:ℝ)) D volume))
    ((at_anchor ha hv x).add (integrable_finsetSum _ hi)) (pointwise D x)
  simp only [Pi.add_apply] at h
  rw [integral_add (at_anchor ha hv x) (integrable_finsetSum _ hi),integral_finsetSum _ hi] at h
  simpa only [overlap,integral_indicator ha,integral_indicator (lost_meas ha _),
    setIntegral_const,smul_eq_mul,mul_one] using h

lemma fraction_range (ha : MeasurableSet D) (hv : 0 < volume.real D) (x : ι → Space d) :
    0 ≤ overlap D x / volume.real D ∧ overlap D x / volume.real D ≤ 1 := by
  obtain ⟨h,h'⟩ := overlap_range ha (ENNReal.toReal_pos_iff.mp hv).2.ne x
  exact ⟨div_nonneg h hv.le,div_le_one_of_le₀ h' hv.le⟩

lemma fraction_limit (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (hh : folner A) (x : ι → Space d) :
    Tendsto (fun n => overlap (A n) x / volume.real (A n)) atTop (𝓝 1) := by
  have hz : Tendsto (fun n => ∑ j, volume.real (lost (A n) (pinned x j)) /
      volume.real (A n)) atTop (𝓝 0) := by
    simpa only [lost,sum_const_zero] using tendsto_finsetSum univ
      (fun j _ => hh (pinned x j))
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds (fun n => ?_)
    (fun n => (fraction_range (ha n) (hv n) x).2)
  rw [sub_le_iff_le_add,← sum_div,← add_div,le_div_iff₀ (hv n),one_mul]
  exact union_bound (ha n) (ENNReal.toReal_pos_iff.mp (hv n)).2.ne x

end
end MayerRatios.Shore.Coverage
