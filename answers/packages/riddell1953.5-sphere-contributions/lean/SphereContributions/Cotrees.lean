module

public import SphereContributions.Partition

/-! A pair of disjoint cotrees controls every face of the parameter simplex. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {I X : Type} [DecidableEq I] [DecidableEq X]
variable {b : I → Finset X} {E F R A B : Finset I}
variable {e f g : I} {v x y z : X}

/-- Two maximal forests can be chosen with disjoint complements. -/
theorem cotrees (h : goodKernel b E) :
    ∃ A ∈ maximalForests b E, ∃ B ∈ maximalForests b E,
      Disjoint (E \ A) (E \ B) := by
  obtain ⟨U,W,hu,hU,hW⟩ := forest_cover h
  obtain ⟨A,hA,hua⟩ := hU.extend (show U ⊆ E by rw [← hu]; exact subset_union_left)
  obtain ⟨B,hB,hwb⟩ := hW.extend (show W ⊆ E by rw [← hu]; exact subset_union_right)
  refine ⟨A,hA,B,hB, disjoint_left.mpr ?_⟩
  intro i hi hj
  have hE := (mem_sdiff.mp hi).1
  rw [← hu] at hE
  exact (mem_union.mp hE).elim (fun hv => (mem_sdiff.mp hi).2 (hua hv))
    (fun hv => (mem_sdiff.mp hj).2 (hwb hv))

/-- One estimate holds simultaneously for all parameter sizes. -/
theorem symanzik_bound (h : goodKernel b E) {t : I → ℝ} (ht : ∀ i ∈ E, 0 < t i) :
    ∏ i ∈ E, min 1 (t i) ≤ (symanzik b E t)^2 := by
  obtain ⟨A,hA,B,hB,hd⟩ := cotrees h
  have hs : (E \ A) ∪ (E \ B) ⊆ E := union_subset sdiff_subset sdiff_subset
  have hb {T : Finset I} (hT : T ∈ maximalForests b E) :
      ∏ i ∈ E \ T, min 1 (t i) ≤ symanzik b E t := by
    calc
      _ ≤ ∏ i ∈ E \ T, t i :=
        prod_le_prod₀ (fun _ hi => le_min zero_le_one (ht _ (mem_sdiff.mp hi).1).le)
          (fun i _ => min_le_right _ _)
      _ ≤ _ := single_le_sum
        (f := fun S => ∏ i ∈ E \ S, t i)
        (fun S _ => prod_nonneg fun _ hi => (ht _ (mem_sdiff.mp hi).1).le) hT
  have hpos : 0 ≤ symanzik b E t := sum_nonneg (fun S _ =>
    prod_nonneg fun _ hi => (ht _ (mem_sdiff.mp hi).1).le)
  calc
    _ ≤ ∏ i ∈ (E \ A) ∪ (E \ B), min 1 (t i) :=
      prod_le_prod_of_subset_of_le_one₀ hs
        (fun i hi => le_min zero_le_one (ht i hi).le) (fun _ _ _ => min_le_left _ _)
    _ ≤ _ := by
      rw [prod_union hd, sq]
      exact mul_le_mul (hb hA) (hb hB)
        (prod_nonneg fun _ hi => le_min zero_le_one (ht _ (mem_sdiff.mp hi).1).le) hpos

private theorem prod_power (S : Finset I) (f : I → ℝ) (z : ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i ∈ S, f i)^z = ∏ i ∈ S, (f i)^z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s hs ih =>
    rw [prod_insert hs, prod_insert hs,
      Real.mul_rpow (hf a) (prod_nonneg (fun i _ => hf i)), ih]

theorem density_bound [Fintype I] (h : goodKernel b univ) {t : I → ℝ}
    (ht : t ∈ octant I) :
    ‖density b t‖ ≤ ∏ i, (Real.exp (-t i) * (1 + (t i)^(-(3/4:ℝ)))) := by
  have ht' (i : I) : 0 < t i := ht i (Set.mem_univ _)
  have hz : 0 ≤ symanzik b univ t :=
    sum_nonneg (fun _ _ => prod_nonneg (fun i _ => (ht' i).le))
  have hp (i : I) : 0 < min 1 (t i) := lt_min zero_lt_one (ht' i)
  have htst := symanzik_bound h (fun i _ => ht' i)
  have hpow := Real.rpow_le_rpow_of_nonpos (prod_pos (fun i _ => hp i)) htst
    (by norm_num : -(3/4:ℝ) ≤ 0)
  rw [← Real.rpow_natCast_mul hz,
    show (↑(2:ℕ) : ℝ) * -(3/4:ℝ) = -(3/2:ℝ) by norm_num,
    prod_power _ _ _ (fun i => (hp i).le)] at hpow
  unfold density
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hz _)), prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply hpow.trans
  refine prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hp i).le _) (fun i _ => ?_)
  by_cases hu : 1 ≤ t i
  · rw [min_eq_left hu, Real.one_rpow]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (ht' i).le _)
  · rw [min_eq_right (le_of_not_ge hu)]
    exact le_add_of_nonneg_left zero_le_one

end

end SphereContributions
