module

public import CubeWalk.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

/-- Count all distinct character twists in an ambient regular spectrum. See `lem:orbit`. -/
theorem orbit {ι : Type} (A : Finset ι) (mass : ι → ℕ) (h d m : ℕ)
    (ha : #A * h = 12) (hd : ∀ i ∈ A, d ≤ mass i)
    (hm : ∑ i ∈ A, mass i ≤ 12 * m) : d ≤ h * m := by
  have hc : #A * d ≤ 12 * m := by
    have h1 := (sum_le_sum hd).trans hm
    simpa using h1
  have hp : 0 < #A := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at ha
    simp at ha
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ha]
  exact hc

/-- Budget for rounded products of the small representation matrices. See `lem:rounding`. -/
theorem rounding (u : ℝ) (hu : u ≤ (1 + 5000 / 2^30 : ℝ)^100 - 1) :
    u ≤ 1 / 1000 := by
  exact hu.trans (by norm_num)

private lemma pair (k x y : ℝ) : -(|k| * x^2) - |k| * y^2 ≤ 2 * (k * x * y) := by
  rcases le_total 0 k with hk | hk
  · rw [abs_of_nonneg hk]
    linarith only [mul_nonneg hk (sq_nonneg (x+y))]
  · rw [abs_of_nonpos hk]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg (x-y))]

/-- Absolute row sums bound the quadratic form from below. See `lem:rows`. -/
theorem rows {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (u : ι → ℝ) (a : ℝ)
    (hs : ∀ i j, K i j = K j i) (hb : ∀ i, ∑ j, |K i j| ≤ a) :
    -a * ip u u ≤ form K u := by
  have one : (∑ i, ∑ j, |K i j| * (u i)^2) ≤ a * ip u u := by
    unfold ip
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul, sq]
    exact mul_le_mul_of_nonneg_right (hb i) (mul_self_nonneg _)
  have two : (∑ i, ∑ j, |K i j| * (u j)^2) ≤ a * ip u u := by
    rw [sum_comm]
    apply le_trans _ one
    apply sum_le_sum
    intro j _
    exact sum_le_sum fun i _ => le_of_eq (by rw [hs i j])
  have tot := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair (K i j) (u i) (u j)
  simp_rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at tot
  unfold form
  linarith only [tot, one, two]

/-- Integer Gram verification and operator rounding bound the face block. See `thm:enclosure`. -/
theorem enclosure {ι : Type} [Fintype ι] (F A G : ι → ι → ℝ) (u : ι → ℝ)
    (hg : 0 ≤ form G u)
    (hs : ∀ i j, defect A G i j = defect A G j i)
    (hb : ∀ i, ∑ j, |defect A G i j| ≤ 1 / 96)
    (he : form F u - form A u ≤ 1 / 1000 * ip u u) :
    form F u ≤ 197 / 200 * ip u u := by
  have low := rows (defect A G) u (1 / 96) hs hb
  have exactG : form (defect A G) u = 31 / 32 * ip u u - form A u - form G u := by
    unfold form defect ip
    simp_rw [sub_mul, sum_sub_distrib]
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [ite_mul, mul_assoc]
  rw [exactG] at low
  have nn : 0 ≤ ip u u := sum_nonneg fun _ _ => mul_self_nonneg _
  linarith

end CubeWalk
