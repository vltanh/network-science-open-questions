module

public import Quilt.Defs

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Quilt


private lemma finiteSigns {I : Type} (x y : I → ℝ) (t : Finset I) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∑ i ∈ t, s i * x i)^2 + (∑ i ∈ t, s i * y i)^2 ≤
        ∑ i ∈ t, (x i^2 + y i^2) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨s, hs, h⟩ := ih
    let X := ∑ j ∈ t, s j * x j
    let Y := ∑ j ∈ t, s j * y j
    have sign : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ a * (X*x i + Y*y i) ≤ 0 := by
      rcases le_total (X*x i + Y*y i) 0 with hp|hp
      · exact ⟨1, Or.inl rfl, by simpa⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    obtain ⟨a, ha, hd⟩ := sign
    let r := Function.update s i a
    have he (z : I → ℝ) : (∑ j ∈ t, r j * z j) = ∑ j ∈ t, s j * z j := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [r,hji]
    refine ⟨r, fun j => ?_, ?_⟩
    · by_cases hji : j = i
      · simpa [r,hji] using ha
      · simpa [r,hji] using hs j
    rw [sum_insert hi, sum_insert hi, sum_insert hi, he, he]
    have hi' : r i = a := by simp [r]
    rw [hi']
    dsimp [X, Y] at hd
    rcases ha with rfl|rfl <;> linarith

/-- Choose signs with square discrepancy at most the sum of squared norms. See `lem:signs`. -/
theorem signBalance {I : Type} [Fintype I] (x y : I → ℝ) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∑ i, s i * x i)^2 + (∑ i, s i * y i)^2 ≤ ∑ i, (x i^2 + y i^2) := by
  exact finiteSigns x y univ

private lemma normCost {I : Type} [Fintype I] (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ 32*x i ≤ 1) (sx : ∑ i, x i ≤ 1) :
    ∑ i, x i^2 ≤ 1/32 := by
  have h : ∑ i, x i^2 ≤ ∑ i, (x i)/32 := by
    refine sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_right (hx i).2 (hx i).1]
  rw [← Finset.sum_div] at h
  linarith

private lemma halfMass {I : Type} [Fintype I] (s x : I → ℝ)
    (sx : ∑ i, x i ≤ 1) (hd : (∑ i, s i*x i)^2 ≤ 1/16)
    (e : ℝ) (he : e = 1 ∨ e = -1) : ∑ i, (1+e*s i)*x i/2 ≤ 5/8 := by
  have hx : e * (∑ i, s i*x i) ≤ 1/4 := by
    rcases he with rfl|rfl
    · nlinarith [sq_nonneg ((∑ i, s i*x i) - 1/4)]
    · nlinarith [sq_nonneg ((∑ i, s i*x i) + 1/4)]
  simp_rw [add_mul,one_mul,mul_assoc]
  rw [← Finset.sum_div, sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Split a family into two parts of small weight in both coordinates. See `lem:split`. -/
theorem splitWeights {I : Type} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ 32*x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ 32*y i ≤ 1)
    (sx : ∑ i, x i ≤ 1) (sy : ∑ i, y i ≤ 1) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ e : ℝ, e = 1 ∨ e = -1 →
        (∑ i, (1+e*s i)*x i/2) ≤ 5/8 ∧ (∑ i, (1+e*s i)*y i/2) ≤ 5/8) := by
  obtain ⟨s, hs, h⟩ := signBalance x y
  rw [sum_add_distrib] at h
  have hx' := normCost x hx sx
  have hy' := normCost y hy sy
  refine ⟨s, hs, fun e he => ⟨halfMass s x sx ?_ e he, halfMass s y sy ?_ e he⟩⟩
  · linarith [sq_nonneg (∑ i, s i * y i)]
  · linarith [sq_nonneg (∑ i, s i * x i)]

end Quilt
