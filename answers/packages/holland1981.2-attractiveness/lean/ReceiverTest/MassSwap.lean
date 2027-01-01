module

public import ReceiverTest.Defs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Transport

abbrev Array2 (n : ℕ) := Fin n → Fin n → ℝ
abbrev Array4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

variable {n : ℕ}

def exchange (z : Array2 n) (w : Array4 n) (i j : Fin n) :=
  z i j - (∑ a, ∑ b, w i j a b) - (∑ a, ∑ b, w a b i j) +
    (∑ a, ∑ b, w i b a j) + (∑ a, ∑ b, w a j i b)

private lemma swap_13 (v : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, v i j k = ∑ i, ∑ j, ∑ k, v k j i := by
  calc
    _ = ∑ j, ∑ i, ∑ k, v i j k := sum_comm
    _ = ∑ j, ∑ k, ∑ i, v i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

lemma exchange_rows (z : Array2 n) (w : Array4 n) (i : Fin n) :
    ∑ j, exchange z w i j = ∑ j, z i j := by
  simp only [exchange, sum_add_distrib, sum_sub_distrib]
  rw [swap_13 (w i), swap_13 (fun j a b => w a b i j)]
  ring

lemma exchange_cols (z : Array2 n) (w : Array4 n) (j : Fin n) :
    ∑ i, exchange z w i j = ∑ i, z i j := by
  simp only [exchange, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i a => ∑ b, w i j a b), sum_comm (f := fun i a => ∑ b, w a b i j)]
  ring

def masked (F : Fin n → Fin n → Prop) (z : Array2 n) (i j : Fin n) :=
  if F i j then z i j else 0

def eligible (F : Fin n → Fin n → Prop) (i j a b : Fin n) :=
  ¬F a b ∧ ¬F i b ∧ ¬F a j

def donors (F : Fin n → Fin n → Prop) (z : Array2 n) (i j : Fin n) :=
  ∑ a, ∑ b, if eligible F i j a b then z a b else 0

def moves (F : Fin n → Fin n → Prop) (z : Array2 n) (i j a b : Fin n) :=
  if eligible F i j a b then masked F z i j / donors F z i j * z a b else 0

variable (F : Fin n → Fin n → Prop) (z : Array2 n)

lemma donor_bound (i j : Fin n) {h T : ℝ}
    (hz : ∀ a b, 0 ≤ z a b) (ht : ∑ a, ∑ b, z a b = T) (hh : 12*h ≤ T)
    (hs : ∑ a, ∑ b, masked F z a b ≤ h)
    (hr : (∑ a, ∑ b, if F i b then z a b else 0) ≤ h)
    (hc : (∑ a, ∑ b, if F a j then z a b else 0) ≤ h) :
    T/2 ≤ donors F z i j := by
  have h₀ : (∑ a, ∑ b, z a b) ≤ donors F z i j + (∑ a, ∑ b, masked F z a b) +
      (∑ a, ∑ b, if F i b then z a b else 0) + (∑ a, ∑ b, if F a j then z a b else 0) := by
    simp only [donors, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have ha := hz a b
    unfold eligible masked
    split_ifs <;> first | linarith | tauto
  have : 0 ≤ T := ht ▸ sum_nonneg fun a _ => sum_nonneg fun b _ => hz a b
  linarith

lemma moves_sum (i j : Fin n) (h : 0 < donors F z i j) :
    ∑ a, ∑ b, moves F z i j a b = masked F z i j := by
  calc
    _ = masked F z i j / donors F z i j * donors F z i j := by
      conv_rhs => rhs; unfold donors
      simp only [Finset.mul_sum, moves, mul_ite, mul_zero]
    _ = _ := div_mul_cancel₀ _ h.ne'

lemma exchange_forbidden (i j : Fin n) (hf : F i j) (h : 0 < donors F z i j) :
    exchange z (moves F z) i j = 0 := by
  rw [exchange, moves_sum F z i j h]
  simp [moves, eligible, masked, hf]

end Transport

end ReceiverTest
