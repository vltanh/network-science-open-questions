module

public import CutAdvice.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

/-- Optimality forces equality on each parallel component. See `lem:parallel`. -/
theorem parallelPath (u v b r : ℝ) (hf : v ≤ u) (hb : b ≤ r)
    (h : u + r ≤ v + b) : v = u ∧ b = r := by
  constructor <;> linarith

/-- Balancing gives uniform degree and a lower bound for the added ports. See `lem:height`. -/
theorem height (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (i : I) (hd : x i + y i + ∑ j, w i j ≤ D/4) :
    3 * D / 8 ≤ offset w x y D i ∧
    x i + offset w x y D i + (y i + offset w x y D i) + (∑ j, w i j) = D := by
  unfold offset
  constructor <;> linarith

/-- Internal edges account for the loss relative to a sum of equal stars. See `lem:away`. -/
theorem awayValue (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (S : Finset I) :
    away w (x + offset w x y D) (y + offset w x y D) S =
    (S.card : ℝ) * D - ∑ i ∈ S, ∑ j ∈ S, w i j := by
  unfold away cross
  rw [← sum_add_distrib]
  have he : (S.card : ℝ)*D = ∑ _i ∈ S, D := by simp
  rw [he, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, offset]
  linarith [sum_add_sum_compl S (w i)]

/-- The outside minimizers are precisely singleton cuts. See `thm:stars`. -/
theorem stars (I : Type) [Fintype I] (w : I → I → ℝ) (x y : I → ℝ)
    (D : ℝ) (S : Finset I) (hs : S.Nonempty) (hd : 0 < D)
    (hw : ∀ i j, 0 ≤ w i j) (hz : ∀ i, w i i = 0)
    (hr : ∀ i, ∑ j, w i j ≤ D/4) :
    D ≤ away w (x + offset w x y D) (y + offset w x y D) S ∧
    (away w (x + offset w x y D) (y + offset w x y D) S = D ↔ S.card = 1) := by
  rw [awayValue]
  by_cases ho : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
    simp [hz]
  have hc : 2 ≤ S.card := by have := card_pos.mpr hs; omega
  have hc' : (2:ℝ) ≤ S.card := by exact_mod_cast hc
  have hb : (∑ i ∈ S, ∑ j ∈ S, w i j) ≤ S.card * (D/4) := calc
    _ ≤ ∑ _i ∈ S, D/4 := sum_le_sum fun i _ => le_trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hw i j)) (hr i)
    _ = _ := by simp
  have hl : D < S.card * D - ∑ i ∈ S, ∑ j ∈ S, w i j := by
    linarith [mul_le_mul_of_nonneg_right hc' hd.le]
  exact ⟨hl.le, iff_of_false hl.ne' ho⟩

end CutAdvice
