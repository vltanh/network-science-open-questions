module

public import LastCycles.Orbit
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

variable {a : Fin r ↪ ℕ} {z : Fin r → ℕ} {m k j : ℕ} {T : Finset (Fin r)}

lemma desc_split (m k j : ℕ) :
    m.descFactorial (k+j) = m.descFactorial k * (m-k).descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,Nat.sub_sub]
    ring

lemma desc_ratio (m k j : ℕ) :
    (m.descFactorial (k+j):ℝ) / (k.factorial * (j.factorial:ℝ)) =
      (m.choose k:ℝ) * ((m-k).choose j:ℝ) := by
  rw [desc_split,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h : 0 < (k.factorial:ℝ) := by positivity
  have h' : 0 < (j.factorial:ℝ) := by positivity
  field_simp

lemma choose_cancel (m j : ℕ) :
    (∑ i ∈ range (j+1), (-1:ℝ)^i * ((m+1).choose i:ℝ)) =
      (-1:ℝ)^j * (m.choose j:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

lemma choose_truncate (m j : ℕ) :
    |(if m = 0 then (1:ℝ) else 0) - ∑ i ∈ range j, (-1:ℝ)^i * (m.choose i:ℝ)| ≤
      m.choose j := by
  cases j with
  | zero =>
    simp only [range_zero,sum_empty,sub_zero]
    split <;> simp
  | succ j =>
    cases m with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ m =>
      rw [ite_eq_right (by omega),zero_sub,abs_neg,choose_cancel,abs_mul,abs_pow,abs_neg,
        abs_one,one_pow,one_mul,Nat.abs_cast,Nat.choose_succ_succ,Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

def sieveCoeff (k j : ℕ) := (-1:ℝ)^j / (k.factorial * (j.factorial:ℝ))

def sieveBound (k j : ℕ) := 1 / (k.factorial * (j.factorial:ℝ))

lemma sieve_bound_pos (k j : ℕ) : 0 < sieveBound k j := by
  unfold sieveBound; positivity

lemma sieve_error (m k j : ℕ) :
    |(if m = k then (1:ℝ) else 0) -
      ∑ i ∈ range j, sieveCoeff k i * m.descFactorial (k+i)| ≤
        sieveBound k j * m.descFactorial (k+j) := by
  have hj (i : ℕ) : sieveCoeff k i * m.descFactorial (k+i) =
      (m.choose k:ℝ) * ((-1:ℝ)^i * ((m-k).choose i:ℝ)) := by
    unfold sieveCoeff
    rw [div_mul_eq_mul_div,mul_div_assoc,desc_ratio]
    ring
  have hb : sieveBound k j * m.descFactorial (k+j) =
      (m.choose k:ℝ) * ((m-k).choose j:ℝ) := by
    rw [sieveBound,div_mul_eq_mul_div,one_mul,desc_ratio]
  have hx : (if m = k then (1:ℝ) else 0) =
      (m.choose k:ℝ) * (if m-k = 0 then (1:ℝ) else 0) := by
    rcases lt_trichotomy m k with h|rfl|h
    · simp [Nat.choose_eq_zero_of_lt h,h.ne]
    · simp
    simp [h.ne',Nat.sub_ne_zero_of_lt h]
  simp only [hj,hb,hx,← mul_sum,← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (choose_truncate _ _) (by positivity)

end LastCycles
