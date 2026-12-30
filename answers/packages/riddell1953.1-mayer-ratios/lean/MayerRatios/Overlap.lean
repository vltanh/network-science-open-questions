module

public import MayerRatios.Volume
public import MayerRatios.TestBlock

@[expose] public section

namespace MayerRatios.Box

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Test

variable {d : ℕ} {ι : Type} [Fintype ι] {f : Space d → ℝ} {D : Set (Space d)}

lemma confined (hD : MeasurableSet D) : Measurable (inside (ι := ι) D) :=
  Finset.measurable_prod _ fun j _ =>
    (measurable_const.indicator hD).comp (measurable_pi_apply j)

lemma confines (D : Set (Space d)) (x : ι → Space d) :
    0 ≤ inside D x ∧ inside D x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
    prod_le_one₀ (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      fun _ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩

lemma support (D : Set (Space d)) (x : ι → Space d) (j : ι) :
    inside D x ≤ D.indicator (fun _ => (1:ℝ)) (x j) := by
  by_cases hj : x j ∈ D
  · rw [Set.indicator_of_mem hj]
    exact (confines D x).2
  rw [inside,← mul_prod_erase _ _ (mem_univ j),Set.indicator_of_notMem hj,zero_mul]

def overlap (D : Set (Space d)) (x : ι → Space d) :=
  ∫ a, inside D (translate x a)

lemma anchor (D : Set (Space d)) (x : ι → Space d) (a : Space d) :
    inside D (translate x a) ≤ D.indicator (fun _ => (1:ℝ)) a := by
  have h := support D (translate x a) none
  rwa [show translate x a none = a from zero_add a] at h

lemma at_anchor (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (x : ι → Space d) :
    Integrable (fun a => inside D (translate x a)) volume := by
  refine (integrable_indicator_iff hD |>.mpr (integrableOn_const hV)).mono_nonneg
    ((confined hD).comp ?_).aestronglyMeasurable
    (Eventually.of_forall fun a => (confines D (translate x a)).1)
    (Eventually.of_forall (anchor D x))
  exact Measurable.of_eval fun _ => measurable_const.add measurable_id

lemma overlap_range (hD : MeasurableSet D) (hV : volume D ≠ ⊤) (x : ι → Space d) :
    0 ≤ overlap D x ∧ overlap D x ≤ volume.real D := by
  refine ⟨integral_nonneg fun a => (confines _ _).1,?_⟩
  rw [← integral_indicator_one hD]
  exact integral_mono (at_anchor hD hV _) ((integrable_indicator_iff hD).mpr (integrableOn_const hV)) (anchor D x)

lemma cubeVolume (d N : ℕ) : volume.real (cube d N) = (N:ℝ)^d := by
  have h : (0 : Space d) ≤ (fun _ => (N:ℝ)) := fun _ => Nat.cast_nonneg N
  simp [cube,Measure.real,Real.volume_Icc_pi_toReal h]

lemma cubeFinite (d N : ℕ) : volume (cube d N) ≠ ⊤ :=
  isCompact_Icc.measure_ne_top


def displacement (x : ι → Space d) := ∑ j, ∑ i, |pinned x j i|

lemma displacement_bound (x : ι → Space d) (j : Option ι) (i : Fin d) :
    |pinned x j i| ≤ displacement x := by
  refine (single_le_sum (s := univ) (f := fun k => |pinned x j k|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans ?_
  exact single_le_sum (f := fun k => ∑ u, |pinned x k u|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)

lemma interior (x : ι → Space d) (N : ℕ) (hN : 2*displacement x ≤ N) :
    ((N:ℝ)-2*displacement x)^d ≤ overlap (cube d N) x := by
  let B := displacement x
  let D := Set.Icc (fun _ : Fin d => B) (fun _ => (N:ℝ)-B)
  have h : (fun _ : Fin d => B) ≤ (fun _ => (N:ℝ)-B) :=
    fun _ => show B ≤ (N:ℝ)-B by dsimp [B]; linarith
  have hg : volume.real D = ((N:ℝ)-2*displacement x)^d := by
    simp [D,Measure.real,Real.volume_Icc_pi_toReal h,B,sub_sub, two_mul]
  rw [← hg,← integral_indicator_one measurableSet_Icc]
  refine integral_mono ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_ne_top))
    (at_anchor measurableSet_Icc (cubeFinite d N) x) (fun a => ?_)
  change D.indicator (fun _ => (1:ℝ)) a ≤ inside (cube d N) (translate x a)
  by_cases ha : a ∈ D
  · rw [Set.indicator_of_mem ha,inside]
    refine le_of_eq (prod_eq_one fun j _ => ?_).symm
    apply Set.indicator_of_mem
    have hp (i : Fin d) := abs_le.mp (displacement_bound x j i)
    constructor
    · intro i
      change 0 ≤ pinned x j i + a i
      have hl : displacement x ≤ a i := ha.1 i
      linarith only [hl,(hp i).1]
    intro i
    change pinned x j i + a i ≤ (N:ℝ)
    have hu : a i ≤ (N:ℝ)-displacement x := ha.2 i
    linarith only [hu,(hp i).2]
  rw [Set.indicator_of_notMem ha]
  exact (confines _ _).1

lemma fraction (x : ι → Space d) (N : ℕ) :
    0 ≤ overlap (cube d N) x / (N:ℝ)^d ∧ overlap (cube d N) x / (N:ℝ)^d ≤ 1 := by
  obtain ⟨h,h'⟩ := overlap_range (D := cube d N) measurableSet_Icc (cubeFinite d N) x
  rw [cubeVolume] at h'
  exact ⟨div_nonneg h (by positivity),div_le_one_of_le₀ h' (by positivity)⟩

lemma coverage (x : ι → Space d) :
    Tendsto (fun N => overlap (cube d N) x / (N:ℝ)^d) atTop (𝓝 1) := by
  have hc : Tendsto (fun N : ℕ => (1 - 2*displacement x / (N:ℝ))^d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := 2*displacement x) tendsto_natCast_atTop_atTop)).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_
    (Eventually.of_forall fun N => (fraction x N).2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*displacement x)),
    eventually_gt_atTop 0] with N hN hn
  rw [show (1:ℝ) - 2*displacement x / N = (N-2*displacement x)/(N:ℝ) by
    rw [sub_div, div_self (by positivity : (N:ℝ) ≠ 0)],div_pow]
  exact div_le_div_of_nonneg_right (interior x N hN) (by positivity)

end
end MayerRatios.Box
