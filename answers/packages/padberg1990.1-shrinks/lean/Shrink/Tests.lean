module

public import Shrink.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Shrink

variable {V : Type} [Fintype V]

/-- A singleton witness reduces to edge thresholds. See `lem:witness`. -/
theorem witness (a b c x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triangle a b c x y ↔ a ≤ c ∨ b ≤ c ∨ (a - x ≤ c ∧ b - y ≤ c) := by
  unfold triangle
  simp only [sub_le_iff_le_add]
  have ha : a ≤ c → a ≤ c+x := fun h => by linarith
  have hb : b ≤ c → b ≤ c+y := fun h => by linarith
  tauto

/-- A path test fails by the sum of positive row differences. See `lem:shortfall`. -/
theorem shortfall (I : Type) (S : Finset I) (x y : I → ℝ) (c : ℝ) :
    paths c S x y = star c S x - ∑ i ∈ S, max (x i - y i) 0 := by
  have he : ∑ i ∈ S, min (x i) (y i) =
      ∑ i ∈ S, (x i - max (x i - y i) 0) := by
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (x i) (y i) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  unfold paths star
  rw [he, sum_sub_distrib, add_sub_assoc]

/-- Columns of positive shortfall certify strict rejection. See `lem:reject`. -/
theorem reject (I : Type) (S A : Finset I) (x y : I → ℝ) (c q t : ℝ)
    (ha : A ⊆ S) (hf : ∀ i ∈ A, t ≤ x i - y i)
    (hd : star c S x - q < A.card * t) : paths c S x y < q := by
  rw [shortfall]
  have he : #A * t ≤ ∑ i ∈ S, max (x i - y i) 0 := calc
    _ = ∑ _i ∈ A, t := by simp
    _ ≤ ∑ i ∈ A, max (x i - y i) 0 :=
      sum_le_sum fun i hi => le_max_of_le_left (hf i hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => le_max_right _ _
  linarith


/-- The bad column count bounds the shortfall of a singleton. See `lem:accept`. -/
theorem accept (I : Type) (S B : Finset I) (x y : I → ℝ) (c q : ℝ)
    (hx : ∀ i ∈ S, x i ≤ 1) (hy : ∀ i ∈ S, 0 ≤ y i)
    (hb : ∀ i ∈ S, i ∉ B → 1 ≤ y i) (hd : q + B.card ≤ star c S x) :
    q ≤ paths c S x y := by
  rw [shortfall]
  have he : (∑ i ∈ S, max (x i - y i) 0) ≤ (#B : ℝ) := calc
    (∑ i ∈ S, max (x i - y i) 0) ≤ ∑ i ∈ S, if i ∈ B then (1:ℝ) else 0 := by
      refine sum_le_sum fun i hi => ?_
      have h1 := hx i hi
      have h2 := hy i hi
      split
      · exact max_le (by linarith) (by norm_num)
      · rename_i h
        exact max_le (by linarith [hb i hi h]) le_rfl
    _ = (#(S ∩ B) : ℝ) := by rw [sum_ite_mem S B (fun _ => (1:ℝ))]; simp
    _ ≤ _ := Nat.cast_le.mpr (card_le_card inter_subset_right)
  linarith

/-- Domination on every remaining node certifies equality. See `lem:dominated`. -/
theorem dominated (I : Type) (S : Finset I) (x y : I → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, x i ≤ y i) : paths c S x y = star c S x := by
  unfold paths star
  exact congrArg (c + ·) (sum_congr rfl fun i hi => min_eq_left (h i hi))

end Shrink
