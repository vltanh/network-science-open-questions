module

public import DiameterThree.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open Matrix

variable {V : Type} [Fintype V]

abbrev Kernel (V : Type) := Matrix V V ℝ

def good (A : Kernel V) : Prop := ∀ i j, 0 ≤ A i j

def total (x : V → ℝ) := ∑ i, x i

def volume (d : ℝ) := d^3 - d^2 + d + 1

def ball (A : Kernel V) (d : ℝ) :=
  A * (A*A) + A*A - (2*(d-1)) • A + (1-d) • (1 : Kernel V)

structure Flat (A : Kernel V) (d : ℝ) : Prop where
  pos : good A
  sym : Aᵀ = A
  row : A *ᵥ 1 = d • (1 : V → ℝ)

variable {A B C : Kernel V} {x y : V → ℝ} {d : ℝ}

lemma flipDot (h : Aᵀ = A) (x y : V → ℝ) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma exchange (h : Aᵀ = A) (x y : V → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [flipDot h, dotProduct_comm]

lemma dotOnes (x : V → ℝ) : x ⬝ᵥ (1 : V → ℝ) = total x := by
  simp [dotProduct, total]

lemma onesDot (x : V → ℝ) : (1 : V → ℝ) ⬝ᵥ x = total x := by
  rw [dotProduct_comm, dotOnes]

lemma total_add (x y : V → ℝ) : total (x+y) = total x + total y := by
  simp [total, sum_add_distrib]

lemma total_sub (x y : V → ℝ) : total (x-y) = total x - total y := by
  simp [total, sum_sub_distrib]

lemma total_mul (a : ℝ) (x : V → ℝ) : total (a • x) = a * total x := by
  simp [total, mul_sum]

lemma dotPos (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x ⬝ᵥ y :=
  sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)

lemma dotLE {z : V → ℝ} (hx : 0 ≤ x) (hy : y ≤ z) : x ⬝ᵥ y ≤ x ⬝ᵥ z :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (hx i)

lemma dotLE' {z : V → ℝ} (hz : 0 ≤ z) (h : x ≤ y) : x ⬝ᵥ z ≤ y ⬝ᵥ z :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hz i)

lemma good.pos (ha : good A) (hx : 0 ≤ x) : 0 ≤ A *ᵥ x :=
  fun i => dotPos (ha i) hx

lemma good.mono (ha : good A) (h : x ≤ y) : A *ᵥ x ≤ A *ᵥ y :=
  fun i => dotLE (ha i) h

lemma good.mul (ha : good A) (hb : good B) : good (A * B) := by
  intro i j
  exact sum_nonneg fun k _ => mul_nonneg (ha i k) (hb k j)

omit [Fintype V] in
lemma good.add (ha : good A) (hb : good B) : good (A + B) :=
  fun i j => add_nonneg (ha i j) (hb i j)

lemma atEdge (ha : good A) (hb : good B) (i u j : V) : A i u * B u j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun k => A i k * B k j)
    (fun k _ => mul_nonneg (ha i k) (hb k j)) (mem_univ u)

lemma atVec (ha : good A) (hx : 0 ≤ x) (i j : V) : A i j * x j ≤ (A *ᵥ x) i :=
  single_le_sum (f := fun k => A i k * x k)
    (fun k _ => mul_nonneg (ha i k) (hx k)) (mem_univ j)

lemma across (ha : good A) (hb : good B) {i u j : V}
    (hu : 1 ≤ A i u) (hv : 1 ≤ B u j) : 1 ≤ (A * B) i j :=
  (one_le_mul_of_one_le_of_one_le hu hv).trans (atEdge ha hb i u j)

lemma Flat.total (h : Flat A d) (x : V → ℝ) :
    DiameterThree.total (A *ᵥ x) = d * DiameterThree.total x := by
  rw [← onesDot, flipDot h.sym, h.row, smul_dotProduct, smul_eq_mul, onesDot]

lemma Flat.row_i (h : Flat A d) (i : V) : ∑ j, A i j = d := by
  simpa [mulVec, dotProduct] using congrFun h.row i

lemma Flat.row_ball (h : Flat A d) : ball A d *ᵥ 1 = volume d • (1 : V → ℝ) := by
  simp only [ball, add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec,
    one_mulVec, h.row, mulVec_smul]
  ext i
  simp [volume]
  ring

lemma Flat.sym_ball (h : Flat A d) : (ball A d)ᵀ = ball A d := by
  simp [ball, h.sym, mul_assoc]

lemma Flat.ball_total (h : Flat A d) (x : V → ℝ) :
    DiameterThree.total (ball A d *ᵥ x) = volume d * DiameterThree.total x := by
  rw [← onesDot, flipDot h.sym_ball, h.row_ball, smul_dotProduct, smul_eq_mul, onesDot]


lemma Flat.energy (h : Flat A d) (x : V → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ d * (x ⬝ᵥ x) := by
  have a : 2 * (x ⬝ᵥ A *ᵥ x) ≤
      (x*x) ⬝ᵥ A *ᵥ 1 + (1 : V → ℝ) ⬝ᵥ A *ᵥ (x*x) := by
    simp only [mulVec, dotProduct, mul_sum, ← sum_add_distrib, Pi.mul_apply, Pi.one_apply]
    refine sum_le_sum (fun i _ => sum_le_sum fun j _ => ?_)
    nlinarith only [mul_nonneg (h.pos i j) (sq_nonneg (x i - x j))]
  rw [exchange h.sym 1 (x*x), h.row, dotProduct_smul, smul_eq_mul, dotOnes] at a
  change 2 * (x ⬝ᵥ A *ᵥ x) ≤ d * (x ⬝ᵥ x) + d * (x ⬝ᵥ x) at a
  linarith

lemma Flat.energy_bound (h : Flat A d) (x : V → ℝ) (a : ℝ)
    (ha : 4*a ≤ 3*d^2 - 6*d + 7) :
    a * (x ⬝ᵥ A *ᵥ (1-x)) + (volume d - d*a) * (x ⬝ᵥ (1-x)) ≤
    x ⬝ᵥ ball A d *ᵥ (1-x) := by
  have b := h.energy (A *ᵥ x + ((d+1)/2) • x)
  have c := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (h.energy x))
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ← flipDot h.sym] at b
  rw [mulVec_sub, h.row, mulVec_sub, h.row_ball]
  simp only [ball, add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, volume]
  linarith only [b,c]

end DiameterThree
