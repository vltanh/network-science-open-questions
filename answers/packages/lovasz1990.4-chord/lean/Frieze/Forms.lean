module

public import Frieze.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Frieze

variable {X I : Type}

/-- The edge difference is adjoint to the signed incidence map. See `lem:parts`. -/
theorem parts (n : ℕ) (x y : Vec) :
    prodSum (n+1) x (bd n y) = prodSum n (jump x) y := by
  unfold prodSum bd
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_range_succ, sum_range_succ' (fun x_1 => x x_1 * leftVal y x_1)]
  simp only [leftVal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero,
    trim, lt_self_iff_false]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp [jump, mem_range.mp hi, sub_mul]

private theorem mass_bd (n : ℕ) (x : Vec) :
    mass2 (n+1) (bd n x) = 2 * mass2 n x - prodSum n (hop n x) x := by
  have h : mass2 (n+1) (bd n x) = prodSum (n+1) (bd n x) (bd n x) := by
    simp only [mass2, prodSum, pow_two]
  rw [h, parts]
  unfold mass2 prodSum
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [jump, bd, hop, leftVal, trim, mem_range.mp hi, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel]
  ring

private theorem symmetry (n : ℕ) (x y : Vec) :
    prodSum n (hop n x) y = prodSum n (hop n y) x := by
  have h (u v : Vec) :
      prodSum (n+1) (bd n u) (bd n v) =
        2 * prodSum n u v - prodSum n (hop n u) v := by
    rw [parts]
    unfold prodSum
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [jump, bd, hop, leftVal, trim, mem_range.mp hi, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    ring
  have swap (m : ℕ) (u v : Vec) : prodSum m u v = prodSum m v u :=
    sum_congr rfl fun i _ => mul_comm (u i) (v i)
  have h' := swap (n+1) (bd n x) (bd n y)
  rw [h, h, swap n x y] at h'
  linarith

private theorem cross {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    2 * x * y ≤ x^2 / a * b + y^2 / b * a := by
  field_simp
  nlinarith [sq_nonneg (x*b - y*a)]

private theorem estimate {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w)
    (y : Vec) (s : ℝ) (hs : s^2 = 1) :
    s * prodSum n (hop n y) y ≤ c * mass2 n y := by
  let z : Vec := fun i => y i ^ 2 / w i
  have bound (i : ℕ) (hi : i < n) :
      2 * (s * (hop n y i * y i)) ≤ hop n z i * w i + hop n w i * z i := by
    have pair (j : ℕ) (hj : j < n) :
        2 * (s * (y j * y i)) ≤ z j * w i + w j * z i := by
      have h := cross (hw j hj).1 (hw i hi).1 (s * y j) (y i)
      rw [mul_pow, hs, one_mul] at h
      unfold z
      linarith
    have h₁ : 2 * (s * (leftVal y i * y i)) ≤ leftVal z i * w i + leftVal w i * z i := by
      by_cases hi' : i = 0
      · simp [leftVal, hi']
      simpa [leftVal, hi'] using pair (i-1) (by omega)
    have h₂ : 2 * (s * (trim n y (i+1) * y i)) ≤
        trim n z (i+1) * w i + trim n w (i+1) * z i := by
      by_cases hi' : i+1 < n
      · simpa [trim, hi'] using pair (i+1) hi'
      simp [trim, hi']
    unfold hop
    linarith
  have total : 2 * (s * prodSum n (hop n y) y) ≤
      prodSum n (hop n z) w + prodSum n (hop n w) z := by
    unfold prodSum
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => bound i (mem_range.mp hi)
  have endpt : prodSum n (hop n w) z ≤ c * mass2 n y := by
    unfold prodSum mass2
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hp, hm⟩ := hw i (mem_range.mp hi)
    have hz : 0 ≤ z i := div_nonneg (sq_nonneg _) hp.le
    refine (mul_le_mul_of_nonneg_right hm hz).trans_eq ?_
    unfold z
    field_simp
  rw [symmetry n z w] at total
  linarith

/-- Positive weights for path adjacency control the squared norm of incidence. See `lem:dirichlet`. -/
theorem dirichlet {n : ℕ} {c : ℝ} {w : Vec} (hw : Ground n c w) (y : Vec) :
    (2-c) * mass2 n y ≤ mass2 (n+1) (bd n y) ∧
    mass2 (n+1) (bd n y) ≤ (2+c) * mass2 n y := by
  have upper := estimate hw y 1 (by norm_num)
  have lower := estimate hw y (-1) (by norm_num)
  rw [mass_bd]
  constructor <;> linarith

end Frieze
