module

public import MayerRatios.Enclosure
public import MayerRatios.SoftVolume
public import MayerRatios.BarrierLapContinuous

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

open Barrier.Interval (section_volume)

private lemma near_interval {L : ℝ} {x y : Space 1} (hx : x ∈ sectionBox L)
    (hy : y ∉ Set.Icc (fun _ : Fin 1 => (-6:ℝ)) (fun _ => L+6)) :
    6 ≤ |(x-y) 0| := by
  by_contra! h
  have ha := hx.1 0
  have hb := hx.2 0
  rw [Pi.zero_apply] at ha
  rw [Pi.sub_apply,abs_lt] at h
  apply hy
  constructor <;> intro j <;> rw [Subsingleton.elim j 0] <;> dsimp at * <;> linarith [h.1,h.2]

/-- The free interval has at least the bulk pressure per unit length.
Paying for the interaction range at each end gives the reverse comparison. -/
theorem envelope (hf : Law f) (t L : ℝ) (hL : 0 ≤ L) :
    Real.exp (L*physicalPressure f t) ≤ realPartition f (sectionBox L) t ∧
    realPartition f (sectionBox L) t ≤ Real.exp ((L+12)*physicalPressure f t) := by
  let A := sectionBox L
  let B : Set (Space 1) := Set.Icc (fun _ => -6) (fun _ => L+6)
  have hB : MeasurableSet B := measurableSet_Icc
  have hv : volume B ≠ ⊤ := measure_Icc_lt_top.ne
  have hab : A ⊆ B := Set.Icc_subset_Icc (fun _ => by change (-6:ℝ) ≤ 0; norm_num)
    (fun _ => by change L ≤ L+6; linarith)
  have hvol : volume.real B = L+12 := by
    simp only [B,Measure.real,Real.volume_Icc_pi,Fin.prod_univ_one]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have hz : crossing f A Bᶜ = 0 := by
    have h : ∀ x ∈ A, (∫ y in Bᶜ, f (x-y)) = 0 := by
      intro x hx
      refine (setIntegral_congr_fun hB.compl (g := fun _ => (0:ℝ))
        fun y hy => hf.far _ (near_interval hx hy)).trans ?_
      simp
    exact (setIntegral_congr_fun (show MeasurableSet A from measurableSet_Icc)
      (g := fun _ => (0:ℝ)) h).trans (by simp)
  have hnn (D E : Set (Space 1)) : 0 ≤ crossing f D E :=
    integral_nonneg fun _ => integral_nonneg fun _ => hf.nonneg _
  have hp := Physical.positive hf.toRepulsive measurableSet_Icc (finite_box L) t
  constructor
  · apply (Real.le_log_iff_exp_le hp).mp
    have h := (freeBoundary (A := sectionBox L) (by decide) hf.toRepulsive measurableSet_Icc (finite_box L) t).1
    rw [section_volume,max_eq_left hL] at h
    exact sub_nonneg.mp ((mul_nonneg (by positivity) (hnn _ _)).trans h)
  apply (Real.log_le_iff_le_exp hp).mp
  have h := guardPressure (A := A) (by decide) hf.toRepulsive measurableSet_Icc hB hv hab t
  dsimp only at h
  rw [hz,hvol,mul_zero,add_zero] at h
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hnn _ _))) h

lemma partition_tail (hf : Law f) (t L : ℝ) :
    HasSum (fun n => gasCoeff f (sectionBox L) (n+1) * Real.exp t^(n+1))
      (realPartition f (sectionBox L) t - 1) := by
  have h := Physical.partition_sum (D := sectionBox L) hf.toRepulsive measurableSet_Icc (finite_box L) t
  rw [← hasSum_nat_add_iff' 1, sum_range_one,Canon.gas_zero (D := sectionBox L) f measurableSet_Icc,pow_zero,
    one_mul] at h
  exact h

lemma strictlyPositive (hf : Law f) (t : ℝ) : 0 < physicalPressure f t := by
  refine lt_of_le_of_ne ((thermodynamic (by decide) hf.toRepulsive).2.1 t).1 ?_
  intro he
  have hh := (Soft.transform hf one_pos 0).2
  have hzero (L : ℝ) (hL : L ∈ Set.Ici (0:ℝ)) : Real.exp (-1*L) *
      gasCoeff f (sectionBox L) (0+1) = 0 := by
    have hb := (envelope hf t L hL).2
    rw [← he,mul_zero,Real.exp_zero] at hb
    have hs := partition_tail hf t L
    have hl := hs.summable.le_tsum 0 (fun n _ =>
      mul_nonneg (section_nonneg hf.toRepulsive _ L) (pow_nonneg (Real.exp_pos _).le _))
    rw [hs.tsum_eq] at hl
    rw [le_antisymm (nonpos_of_mul_nonpos_left
      (hl.trans (sub_nonpos.mpr hb)) (pow_pos (Real.exp_pos t) _)) (section_nonneg
        hf.toRepulsive _ L),mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun _ => (0:ℝ)) hzero] at hh
  norm_num [walk] at hh

end
end MayerRatios.Soft
