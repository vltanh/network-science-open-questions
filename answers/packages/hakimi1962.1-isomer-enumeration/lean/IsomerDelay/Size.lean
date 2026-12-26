module

public import IsomerDelay.Volume
public import Mathlib.Data.Fintype.Prod

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

theorem packet_size {m n : ℕ} (hp : 0 < m) (hn : 0 < n) :
    ∃ k : ℕ, 2^k ≤ m ∧ (2^k = 1 ∨ n * 2^k ≤ m) ∧ m < 2 * n * 2^k := by
  by_cases h : n ≤ m
  · have pos : 0 < m / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa)
    let k := Nat.log 2 (m/n)
    have left : 2^k ≤ m/n := Nat.pow_log_le_self _ pos.ne'
    have right : m/n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    refine ⟨k, left.trans (Nat.div_le_self _ _), .inr ?_, ?_⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hn).mp left
    · rw [show 2 * n * 2^k = 2^(k+1) * n by ring]
      exact (Nat.div_lt_iff_lt_mul hn).mp right
  · exact ⟨0, by simp; omega, .inl rfl, by simp; omega⟩

variable [Fintype V]

theorem largest (hp : 0 < mass X) :
    ∃ a b, 0 < X a b ∧ mass X ≤ Fintype.card V ^ 2 * X a b := by
  obtain ⟨i, j, hij⟩ := exists_pair hp
  obtain ⟨⟨a, b⟩, _, top⟩ := exists_max_image (univ : Finset (V × V))
    (fun z => X z.1 z.2) ⟨(i,j), mem_univ _⟩
  refine ⟨a, b, hij.trans_le (top (i,j) (mem_univ _)), ?_⟩
  calc
    mass X ≤ ∑ _i : V, ∑ _j : V, X a b :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => top (i,j) (mem_univ _)
    _ = _ := by simp [sq, mul_assoc]

theorem choose_packet (hp : 0 < mass X) :
    ∃ a b k, 0 < X a b ∧ 2^k ≤ X a b ∧ (2^k = 1 ∨ Fintype.card V ^ 2 * 2^k ≤ X a b) ∧
      mass X ≤ (2 * Fintype.card V ^ 4) * 2^k := by
  obtain ⟨a,b,h,hmax⟩ := largest hp
  have n : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  obtain ⟨k, h1, h2, h3⟩ := packet_size h (Nat.pow_pos (n := 2) n)
  refine ⟨a,b,k,h,h1,h2,?_⟩
  refine (hmax.trans (Nat.mul_le_mul_left _ h3.le)).trans ?_
  exact le_of_eq (by ring)

end IsomerDelay
