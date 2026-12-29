module

public import SwapEnergy.Stars

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwapEnergy

variable {V : Type}

variable [Fintype V] {G : V → V → ℝ} {d : ℝ}

theorem path_nn (hg : Regular G d) (w i : V) : 0 ≤ paths G w i :=
  sum_nonneg fun j _ => mul_nonneg (hg.nn w j) (hg.nn i j)

theorem path_cap (hg : Regular G d) (w i : V) : paths G w i ≤ d := by
  calc
    _ ≤ ∑ j, G w j := sum_le_sum fun j _ => mul_le_of_le_one_right (hg.nn w j) (hg.cap i j)
    _ = d := hg.mass w

theorem path_sym (G : V → V → ℝ) (w i : V) : paths G w i = paths G i w :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem path_mass (hg : Regular G d) (w : V) : ∑ i, paths G w i = d^2 := by
  have hc (j : V) : ∑ i, G i j = d :=
    (sum_congr rfl fun i _ => hg.sym i j).trans (hg.mass j)
  unfold paths row
  rw [sum_comm]
  simp only [← mul_sum, hc, ← sum_mul, hg.mass, sq]

private def through (A B : V → V → ℝ) (j i : V) := ∑ w, A w i * B w j

private theorem collect (f : Config V → ℝ) (A B : V → V → ℝ) :
    (∑ w, pair (energy f) (A w) (B w)) = total (through A B) (energy f) := by
  unfold pair total row through
  conv => lhs; arg 2; ext w; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul, energy_sym f j i]

theorem collect_two (f : Config V → ℝ) (hg : Regular G d) :
    (∑ w, pair (energy f) (G w) (G w)) = total (paths G) (energy f) := by
  have h : through G G = paths G := by
    funext j i
    unfold through paths row
    apply sum_congr rfl
    intro w _
    rw [hg.sym w i, hg.sym w j, mul_comm]
  rw [collect, h]

private theorem through_cap (c : ℝ) (hd : 3 ≤ d) (hg : Regular G d) (hb : Bound G c)
    (j i : V) : through G (paths G) j i ≤ d + c*(d-1) := by
  by_cases h : c ≤ d
  · have p (w : V) : G w i * paths G w j ≤
        G i w * c + if w = j then d-c else 0 := by
      rw [hg.sym w i]
      by_cases e : w = j
      · rw [ite_eq_left e]
        nlinarith only [mul_le_mul_of_nonneg_left (path_cap hg w j) (hg.nn i w),
          mul_nonneg (sub_nonneg.mpr (hg.cap i w)) (sub_nonneg.mpr h)]
      rw [ite_eq_right e, add_zero]
      exact mul_le_mul_of_nonneg_left (hb w j e) (hg.nn i w)
    refine (sum_le_sum (s := univ) fun w _ => p w).trans ?_
    rw [sum_add_distrib, ← sum_mul, hg.mass]
    simp only [sum_ite_eq', mem_univ, ite_true]
    linarith
  have e : (∑ w, G i w * d) = d*d := by rw [← sum_mul, hg.mass]
  calc
    _ ≤ ∑ w, G i w * d := sum_le_sum fun w _ => by
      rw [hg.sym w i]
      exact mul_le_mul_of_nonneg_left (path_cap hg w j) (hg.nn i w)
    _ = _ := e
    _ ≤ _ := by nlinarith

/-- A codegree bound caps the average energy along walks of length three. See `lem:triple`. -/
theorem triple {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) :
    (∑ w, pair (energy f) (G w) (paths G w)) ≤
      Fintype.card V * (d^3 + d + c*(d-1)) := by
  have p (j : V) : ∑ i, through G (paths G) j i = d^3 := by
    have hs : (∑ w, paths G w j) = d^2 :=
      (sum_congr rfl fun w _ => path_sym G w j).trans (path_mass hg j)
    unfold through
    rw [sum_comm]
    simp only [← sum_mul, hg.mass, ← mul_sum, hs]
    ring
  have q (j i : V) : 0 ≤ through G (paths G) j i :=
    sum_nonneg fun w _ => mul_nonneg (hg.nn w i) (path_nn hg w j)
  have b (j : V) : row (through G (paths G) j) (energy f j) ≤
      d^3 + d + c*(d-1) := by
    have h := star f j _ (d+c*(d-1)) hf (by nlinarith) (q j) (through_cap c hd hg hb j)
    rw [p] at h
    linarith
  rw [collect]
  refine (sum_le_sum (s := univ) fun j _ => b j).trans ?_
  simp

end SwapEnergy
