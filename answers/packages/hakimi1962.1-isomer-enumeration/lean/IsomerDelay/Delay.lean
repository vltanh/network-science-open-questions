module

public import IsomerDelay.Walk
public import Mathlib.Data.Finset.Prod

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

/-- A packet label has bounded binary length. -/
theorem packet_exponent [Fintype V] {k : ℕ} (live : 0 < mass R)
    (h : (2^k : ℕ) • R ≤ X) : k ≤ Nat.log 2 (mass X) := by
  have le := mass_mono h
  rw [mass_scale] at le
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_right _ live).trans le)

/-- Distinguishing a residual class by its lift and the images of the
interface in a fixed representative bounds the size of a table. -/
theorem table_size {A B I : Type*} [Fintype I]
    (table : Finset A) (seen : Finset B) (lift : A → B) (place : A → I)
    (mem : ∀ x ∈ table, lift x ∈ seen)
    (unique : ∀ x ∈ table, ∀ y ∈ table, lift x = lift y → place x = place y → x = y) :
    table.card ≤ Fintype.card I * seen.card := by
  classical
  have h : table.card ≤ ((univ : Finset I) ×ˢ seen).card := by
    apply card_le_card_of_injOn (fun x => (place x, lift x))
    · intro x hx
      exact mem_product.mpr ⟨mem_univ _, mem x hx⟩
    · intro x hx y hy he
      exact unique x hx y hy (congrArg Prod.snd he) (congrArg Prod.fst he)
  simpa using h

/-- Prefix work charged to the tables already covered by the output queue.
The unit term covers startup and empty input. -/
theorem prefix_work {I : Type*} (paid : Finset I) (work rows : I → ℕ)
    (B A q T : ℕ) (budget : T ≤ B + ∑ i ∈ paid, work i)
    (rate : ∀ i ∈ paid, work i ≤ B * rows i)
    (count : ∀ i ∈ paid, rows i ≤ A * q) :
    T ≤ (B + paid.card * B * A) * (q+1) := by
  have ab : (∑ i ∈ paid, work i) ≤ ∑ _i ∈ paid, B * (A * q) :=
    sum_le_sum fun i hi => (rate i hi).trans (Nat.mul_le_mul_left _ (count i hi))
  simp only [sum_const, Nat.nsmul_eq_mul] at ab
  have le : T ≤ B + paid.card * (B * (A*q)) := budget.trans (Nat.add_le_add_left ab _)
  apply le.trans
  rw [mul_add, mul_one, add_mul]
  simp only [mul_assoc]
  omega

/-- At the j-th scheduled release, either production has finished or
at least j answers have already entered the queue. -/
theorem fifo (p T : ℕ) (q : ℕ → ℕ) (pos : 0 < p)
    (budget : ∀ t ≤ T, t ≤ p * (q t + 1)) :
    (∀ j, 1 ≤ j → j ≤ q T → j ≤ q (min (2 * p * j) T)) ∧
      T ≤ 2 * p * (q T + 1) := by
  constructor
  · intro j hj hT
    rcases le_total (2*p*j) T with le | le
    · rw [min_eq_left le]
      have h := budget _ le
      rw [show 2*p*j = p*(2*j) by ring] at h ⊢
      have bound := Nat.le_of_mul_le_mul_left h pos
      omega
    · rwa [min_eq_right le]
  · exact (budget T le_rfl).trans (Nat.mul_le_mul_right _ (by omega))

end IsomerDelay
