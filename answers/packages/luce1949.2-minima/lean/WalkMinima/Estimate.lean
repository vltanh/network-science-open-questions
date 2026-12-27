module

public import WalkMinima.Loss

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem loss_basic (G : SimpleGraph V) (t : ℕ) (j : V) {D : ℤ} (cap : ∀ i, size G i ≤ D)
    (avg : total G ≤ 2 * Fintype.card V) :
    loss G t j ≤ (D + 2 * (t : ℤ)) * (Fintype.card V : ℤ) ^ t := by
  induction t with
  | zero => simpa only [loss_zero, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one]
      using cap j
  | succ t ih =>
    apply le_trans (loss_sandwich G t j cap).2
    have a := mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg (Fintype.card V))
    have b := mul_le_mul_of_nonneg_right avg
      (show 0 ≤ (Fintype.card V : ℤ) ^ t by positivity)
    rw [pow_succ, Nat.cast_succ]
    linarith only [a, b]

theorem column_estimate (G : SimpleGraph V) (t : ℕ) (j : V) {D : ℤ}
    (cap : ∀ i, size G i ≤ D) (avg : total G ≤ 2 * Fintype.card V) :
    let N : ℤ := Fintype.card V
    let c := (N * size G j + (t + 1 : ℤ) * total G) * N ^ t
    c - (t + 1 : ℤ) * (D + t) * D * N ^ t ≤ loss G (t + 1) j ∧
      loss G (t + 1) j ≤ c := by
  induction t with
  | zero =>
    have e := loss_sandwich G 0 j cap
    simp only [loss_zero, Nat.cast_zero, add_zero, zero_add, pow_zero, one_mul, mul_one] at e ⊢
    have a := mul_le_mul_of_nonneg_left (cap j) (by have := cap j; have := one_le G j; omega : 0 ≤ D)
    constructor <;> linarith only [e.1, e.2, a]
  | succ t ih =>
    have e := loss_sandwich G (t + 1) j cap
    have lo := mul_le_mul_of_nonneg_left ih.1 (Int.natCast_nonneg (Fintype.card V))
    have hi := mul_le_mul_of_nonneg_left ih.2 (Int.natCast_nonneg (Fintype.card V))
    have a := mul_le_mul_of_nonneg_left (loss_basic G (t + 1) j cap avg)
      (by have := cap j; have := one_le G j; omega : 0 ≤ D)
    dsimp only at e ⊢
    simp only [Nat.cast_succ, pow_succ _ t] at a e ⊢
    constructor
    · linarith only [lo, a, e.1]
    · linarith only [hi, e.2]

theorem entry_bound (G : SimpleGraph V) (t : ℕ) (i j : V) {D : ℤ}
    (cap : ∀ x, size G x ≤ D) (avg : total G ≤ 2 * Fintype.card V) :
    (Fintype.card V : ℤ) ^ (t + 1) - walks G (t + 2) i j ≤
      (2 * D + 2 * (t : ℤ)) * (Fintype.card V : ℤ) ^ t := by
  have h := loss_basic G t j cap avg
  have a := sum_le_card_nsmul (part G i) (fun z => walks G (t + 1) z j)
    ((Fintype.card V : ℤ) ^ t) (fun z _ => walk_le G t z j)
  rw [nsmul_eq_mul] at a
  have b := mul_le_mul_of_nonneg_right (cap i)
    (show 0 ≤ (Fintype.card V : ℤ) ^ t by positivity)
  rw [split_step]
  unfold loss at h
  unfold size at b
  linarith only [a, b, h]

theorem partial_row (G : SimpleGraph V) (t : ℕ) (i j : V) {D : ℤ}
    (cap : ∀ x, size G x ≤ D) (avg : total G ≤ 2 * Fintype.card V) :
    let N : ℤ := Fintype.card V
    let s := ∑ z ∈ part G i, walks G (t + 2) z j
    size G i * N ^ (t + 1) - (2 * D + 2 * (t : ℤ)) * D * N ^ t ≤ s ∧
    s ≤ size G i * N ^ (t + 1) := by
  dsimp only
  constructor
  · have h := sum_le_card_nsmul (part G i)
      (fun z => (Fintype.card V : ℤ) ^ (t + 1) - walks G (t + 2) z j)
      _ (fun z _ => entry_bound G t z j cap avg)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
    have hd : 0 ≤ D := by have := cap i; have := one_le G i; omega
    have a := mul_le_mul_of_nonneg_right (cap i)
      (show 0 ≤ (2 * D + 2 * (t : ℤ)) * (Fintype.card V : ℤ) ^ t by positivity)
    unfold size at a ⊢
    linarith only [a, h]
  · simpa only [size, nsmul_eq_mul] using sum_le_card_nsmul (part G i)
      (fun z => walks G (t + 2) z j) _ (fun z _ => walk_le G (t + 1) z j)

/-- Entrywise approximation with an explicit one-sided remainder. See `lem:estimate`. -/
theorem first_order (G : SimpleGraph V) (t : ℕ) (D : ℤ)
    (cap : ∀ i, size G i ≤ D) (avg : total G ≤ 2 * Fintype.card V) (i j : V) :
    let N : ℤ := Fintype.card V
    let a := N ^ (t + 2) - ((size G i + size G j) * N + (t + 1 : ℤ) * total G) * N ^ t
    a ≤ walks G (t + 3) i j ∧ walks G (t + 3) i j ≤
      a + (((t + 3 : ℤ) * (D + t)) * D) * N ^ t := by
  have a := column_estimate G t j cap avg
  have b := partial_row G t i j cap avg
  dsimp only at a b ⊢
  unfold loss at a
  rw [split_step]
  simp only [pow_succ _ (t + 1), pow_succ _ t] at a b ⊢
  constructor
  · linarith only [a.2, b.2]
  · linarith only [a.1, b.1]

end WalkMinima
