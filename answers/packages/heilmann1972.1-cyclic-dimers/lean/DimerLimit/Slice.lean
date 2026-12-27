module

public import DimerLimit.Hoffman
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace DimerLimit

variable {I : Type*} [Fintype I]

abbrev Price (I : Type*) := I → Fin 4

noncomputable def price (p : Price I) (i : I) := (↑(p i).val : ℝ) - 1

noncomputable def dot (p : Price I) (z : I → ℝ) := ∑ i, price p i * z i

def Fits (R : Price I → ℝ) (z : I → ℝ) := ∀ p, dot p z ≤ R p

noncomputable def functional (p : Price I) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, (price p i) • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)

theorem functional_eval (p : Price I) (z : I → ℝ) : functional p z = dot p z := by
  simp [functional,dot]

noncomputable def row (p : Price I ⊕ Bool) : (I → ℝ) →L[ℝ] ℝ :=
  match p with
  | .inl a => functional a
  | .inr true => functional (fun _ => 2)
  | .inr false => functional (fun _ => 0)

def bound (R : Price I → ℝ) (s : ℝ) (p : Price I ⊕ Bool) :=
  match p with
  | .inl a => R a
  | .inr true => s
  | .inr false => -s

theorem row_true (z : I → ℝ) : row (.inr true) z = ∑ i, z i := by
  norm_num [row,functional_eval,dot,price]

theorem row_false (z : I → ℝ) : row (.inr false) z = -∑ i, z i := by
  simp [row,functional_eval,dot,price,sum_neg_distrib]

theorem fit_near [DecidableEq I] {R : Price I → ℝ} {z : I → ℝ} (h : Fits R z) {s ε : ℝ}
    (p : 0 ≤ ε) (near : |(∑ i, z i) - s| ≤ ε) :
    ∀ j ∈ univ, row j z ≤ bound R s j + ε := by
  obtain ⟨a,c⟩ := abs_le.mp near
  rintro (j|(_|_)) _
  · exact (functional_eval j z).trans_le ((h j).trans (le_add_of_nonneg_right p))
  · rw [row_false]
    simp only [bound]
    linarith
  · rw [row_true]
    simp only [bound]
    linarith

/-- Uniform displacement between parallel sections of polytopes
whose constraint coefficients belong to a fixed alphabet. -/
theorem slice_estimate (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : Price I → ℝ, ∀ x z : I → ℝ, Fits R x → Fits R z →
      ∃ y, Fits R y ∧ (∑ i, y i) = ∑ i, z i ∧
        (∑ i, |y i - x i|) ≤ K * |(∑ i, x i) - ∑ i, z i| := by
  obtain ⟨C,p,h⟩ := hoffman (univ : Finset (Price I ⊕ Bool)) row
  refine ⟨Fintype.card I * C,by positivity,?_⟩
  intro R x z hx hz
  have fit : ∀ j ∈ univ, row j z ≤ bound R (∑ i, z i) j := by
    simpa using fit_near hz (le_refl 0) (s := ∑ i, z i) (by simp)
  obtain ⟨y,hy,n⟩ := uniform_distance h (abs_nonneg _) x
    (fit_near hx (abs_nonneg _) le_rfl) ⟨z,fit⟩
  refine ⟨y,fun a => (functional_eval a y).symm.trans_le (hy (.inl a) (mem_univ _)),?_,?_⟩
  · have lo := hy (.inr false) (mem_univ _)
    have hi := hy (.inr true) (mem_univ _)
    rw [row_false,bound] at lo
    rw [row_true,bound] at hi
    linarith
  · calc
      _ ≤ ∑ _ : I, C * |(∑ i, x i) - ∑ i, z i| := by
        refine sum_le_sum fun i _ => ?_
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (y-x) i).trans n
      _ = _ := by simp [mul_assoc]

end DimerLimit
