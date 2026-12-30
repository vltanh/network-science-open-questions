module

public import MayerRatios.Positive
public import MayerRatios.Rods
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {b s : ℝ} {f : Space 1 → ℝ}

lemma gas_shell (b : ℝ) : Repulsive (shell b) := by
  have h₃ := (ShiftRoot.rods_law (a := 3) (by norm_num)).1
  have h₆ := (ShiftRoot.rods_law (a := 6) (by norm_num)).1
  have hm : Measurable (shell b) := by
    have h : Measurable (fun x : Space 1 => |x 0|) := continuous_abs.measurable.comp (measurable_pi_apply _)
    exact Measurable.ite ((measurableSet_lt h measurable_const).union
      ((measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)))
        measurable_const measurable_const
  have hl (x : Space 1) : ShiftRoot.rods 3 x ≤ shell b x := by
    unfold ShiftRoot.rods shell
    split_ifs <;> norm_num
    tauto
  have hu (x : Space 1) : shell b x ≤ ShiftRoot.rods 6 x := by
    unfold ShiftRoot.rods shell
    split_ifs with h h' <;> norm_num
    rcases h with h|h <;> linarith
  have hn (x : Space 1) := (h₃.nonneg x).trans (hl x)
  have hi := h₆.integrable.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa only [Real.norm_of_nonneg (hn x)] using hu x)
  exact ⟨hm,hi,hn,fun x => (hu x).trans (h₆.le_one x),fun x => by simp [shell],
    h₃.pos.trans_le (integral_mono h₃.integrable hi hl)⟩

def sectionBox (L : ℝ) : Set (Space 1) := Set.Icc 0 (fun _ => L)

lemma finite_box (L : ℝ) : volume (sectionBox L) ≠ ⊤ := measure_Icc_lt_top.ne

lemma section_nonneg (hf : Repulsive f) (n : ℕ) (L : ℝ) :
    0 ≤ gasCoeff f (sectionBox L) n :=
  (Canon.gas_range hf measurableSet_Icc (finite_box L) n).1

lemma section_mono (hf : Repulsive f) (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    gasCoeff f (sectionBox x) n ≤ gasCoeff f (sectionBox y) n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine integral_mono (Canon.gas_int (Fin n) hf measurableSet_Icc (finite_box x))
    (Canon.gas_int (Fin n) hf measurableSet_Icc (finite_box y)) fun a => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Canon.boltzmann_range hf a).1
  unfold inside
  apply Finset.prod_le_prod₀
  · exact fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  intro i _
  exact Set.indicator_le_indicator_of_subset (Set.Icc_subset_Icc_right
    (show (fun _ : Fin 1 => x) ≤ fun _ => y from fun _ => h)) (fun _ => zero_le_one) _

end
end MayerRatios.Jacobi
