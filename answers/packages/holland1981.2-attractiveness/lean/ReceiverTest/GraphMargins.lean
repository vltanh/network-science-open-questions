module

public import ReceiverTest.Defs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ}

def out (A : Digraph n) (i : Fin n) := ∑ j, arc A i j
def incoming (A : Digraph n) (j : Fin n) := ∑ i, arc A i j
def both (A : Digraph n) (i j : Fin n) := arc A i j * arc A j i
def locked (A : Digraph n) (i j : Fin n) : Prop := i = j ∨ both A i j = 1
def paired (A : Digraph n) (i : Fin n) := ∑ j, both A i j
def residualOut (A : Digraph n) (i : Fin n) := out A i - paired A i
def residualIn (A : Digraph n) (i : Fin n) := incoming A i - paired A i
def remaining (A : Digraph n) := arcCount A - 2*mutualCount A

variable (A : Digraph n)

lemma bit (i j : Fin n) : arc A i j = 0 ∨ arc A i j = 1 := by
  unfold arc
  split_ifs <;> simp

lemma arc_bound (i j : Fin n) : 0 ≤ arc A i j ∧ arc A i j ≤ 1 := by
  rcases bit A i j with h|h <;> simp [h]

lemma both_symm (i j : Fin n) : both A i j = both A j i := mul_comm _ _

lemma locked_symm (i j : Fin n) : locked A i j ↔ locked A j i := by
  rw [locked,locked,eq_comm (a := i),both_symm A i j]

lemma both_nonneg (i j : Fin n) : 0 ≤ both A i j :=
  mul_nonneg (arc_bound A i j).1 (arc_bound A j i).1

lemma paired_bound (i : Fin n) :
    0 ≤ paired A i ∧ paired A i ≤ out A i ∧ paired A i ≤ incoming A i := by
  refine ⟨sum_nonneg fun j _ => both_nonneg A i j, ?_, ?_⟩
  · exact sum_le_sum fun j _ => mul_le_of_le_one_right (arc_bound A i j).1 (arc_bound A j i).2
  · exact sum_le_sum fun j _ => mul_le_of_le_one_left (arc_bound A j i).1 (arc_bound A i j).2

lemma out_nonneg (i) : 0 ≤ out A i :=
  (paired_bound A i).1.trans (paired_bound A i).2.1

lemma in_nonneg (i) : 0 ≤ incoming A i :=
  (paired_bound A i).1.trans (paired_bound A i).2.2

lemma residual_nonneg (i) : 0 ≤ residualOut A i ∧ 0 ≤ residualIn A i :=
  ⟨sub_nonneg.mpr (paired_bound A i).2.1,sub_nonneg.mpr (paired_bound A i).2.2⟩

lemma arcCount_nonneg : 0 ≤ arcCount A := sum_nonneg fun i _ => out_nonneg A i

lemma mutual_nonneg : 0 ≤ mutualCount A :=
  div_nonneg (sum_nonneg fun i _ => (paired_bound A i).1) (by norm_num)

lemma incoming_nat (j : Fin n) : (columnTotals A j : ℝ) = incoming A j := by
  unfold incoming columnTotals
  push_cast
  refine sum_congr rfl fun i _ => ?_
  unfold arc
  split_ifs <;> simp

lemma arcCount_bound : arcCount A ≤ (n:ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => (arc_bound A i j).2
    _ = _ := by simp [sq]

lemma sum_incoming : ∑ j, incoming A j = arcCount A := sum_comm

lemma sum_paired : ∑ j, paired A j = 2*mutualCount A := by
  unfold mutualCount paired both
  ring

lemma sum_residualOut : ∑ i, residualOut A i = remaining A := by
  unfold residualOut remaining
  rw [sum_sub_distrib,sum_paired]
  rfl

lemma sum_residualIn : ∑ i, residualIn A i = remaining A := by
  unfold residualIn remaining
  rw [sum_sub_distrib,sum_paired,sum_incoming]

lemma nonnegative_delta (hn : 0 < n) {Δ : ℝ} (hΔ : validMargin A Δ) : 0 ≤ Δ :=
  (out_nonneg A ⟨0,hn⟩).trans (hΔ _).1

lemma locked_cost {Δ : ℝ} (hΔ : validMargin A Δ)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≤ Δ) (i : Fin n) :
    (∑ j, if locked A i j then w j else 0) ≤ (1+Δ)^2 := by
  have hd := (out_nonneg A i).trans (hΔ i).1
  calc
    _ ≤ ∑ j, ((if i = j then Δ else 0) + both A i j * Δ) := by
      refine sum_le_sum fun j _ => ?_
      have ha := both_nonneg A i j
      split
      next h =>
        rcases h with he|he
        · rw [ite_eq_left he]
          exact (hw j).trans (le_add_of_nonneg_right (mul_nonneg ha hd))
        · rw [he, one_mul]
          exact (hw j).trans (le_add_of_nonneg_left (by split <;> positivity))
      · split <;> positivity
    _ = Δ + paired A i * Δ := by simp [sum_add_distrib,paired,← sum_mul]
    _ ≤ _ := by nlinarith [(paired_bound A i).2.1.trans (hΔ i).1]

end Margins

end ReceiverTest
