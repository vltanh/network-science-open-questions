module

public import TreePrimes.Valuations

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreePrimes


private lemma increment (k : ℕ) :
    multiplicity 3 (odds (k+1)) =
      multiplicity 3 (odds k) + multiplicity 3 (2*k+1) := by
  rw [odds_succ, Nat.multiplicity_mul (by omega) (odds_pos _).ne', add_comm]

private lemma block (k : ℕ) :
    multiplicity 3 (odds (3*k+1)) = multiplicity 3 (odds (3*k)) := by
  have hz : multiplicity 3 (2*(3*k)+1) = 0 :=
    multiplicity_eq_zero_of_mem_Ioo (k := 2*k) ⟨by omega, by omega⟩
  rw [increment, hz, add_zero]

private lemma middle (k : ℕ) :
    multiplicity 3 (odds (3*k+2)) =
      multiplicity 3 (odds (3*k))+1+ multiplicity 3 (2*k+1) := by
  rw [increment (3*k+1), block, show 2*(3*k+1)+1 = 3*(2*k+1) by omega,
    Nat.multiplicity_mul (by omega) (by omega), Nat.Prime.multiplicity_self, add_assoc]

private lemma last (k : ℕ) :
    multiplicity 3 (odds (3*k-1)) = multiplicity 3 (odds (3*k)) := by
  cases k with
  | zero => rfl
  | succ k =>
    have hz : multiplicity 3 (2*(3*k+2)+1) = 0 :=
      multiplicity_eq_zero_of_mem_Ioo (k := 2*k+1) ⟨by omega, by omega⟩
    rw [show 3*(k+1)-1 = 3*k+2 by omega, show 3*(k+1) = (3*k+2)+1 by omega,
      increment (3*k+2), hz, add_zero]

/-- Each factor in an odd product appears once among the multiples of three. See `lem:tripling`. -/
theorem tripling (k : ℕ) :
    multiplicity 3 (odds (3*k)) = k + multiplicity 3 (odds k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← last, show 3*(k+1)-1 = 3*k+2 by omega, middle, ih, increment k]
    omega

private lemma choose_val (k : ℕ) :
    multiplicity 3 (odds k) =
      multiplicity 3 ((2*k).choose k) + multiplicity 3 k.factorial := by
  have hv := odd_val 3 k (by decide)
  have hm : (2*k).factorial = (2*k).choose k * k.factorial * k.factorial := by
    simpa [show 2*k-k=k by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n:=2*k) (k:=k) (by omega)).symm
  have hf := Nat.factorial_pos k
  have hc := Nat.choose_pos (n:=2*k) (k:=k) (by omega)
  rw [hm, Nat.multiplicity_mul (by positivity) (by positivity),
    Nat.multiplicity_mul (by positivity) (by positivity)] at hv
  omega

private lemma mono (a b : ℕ) (h : a ≤ b) :
    multiplicity 3 (odds a) ≤ multiplicity 3 (odds b) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [increment]; omega

private lemma val (n j : ℕ) :
    padicValRat 3 (term n j) =
      (multiplicity 3 (odds (2*n-j-1)):ℤ) - j -
        (multiplicity 3 (n-2*j).factorial + (multiplicity 3 j.factorial:ℤ)) := by
  rw [term_val, multiplicity_primes (show 3 ≠ 2 by decide), Nat.Prime.multiplicity_self]
  push_cast
  ring

private lemma final_val (n : ℕ) :
    padicValRat 3 (term n (n/2)) = multiplicity 3 ((2*(n/2)).choose (n/2)) := by
  let k := n/2
  have hk : k = n/2 := rfl
  have hf : (n-2*k).factorial = 1 := by
    rcases (show n-2*k = 0 ∨ n-2*k = 1 by omega) with h | h <;> rw [h] <;> rfl
  have hh : multiplicity 3 (odds (2*n-k-1)) = multiplicity 3 (odds (3*k)) := by
    rcases (show 2*n-k-1 = 3*k-1 ∨ 2*n-k-1 = 3*k+1 by omega) with h | h
    · rw [h, last]
    · rw [h, block]
  rw [← hk, val, hf, hh, tripling, choose_val]
  simp

/-- The final summand alone determines the exact valuation at three. See `thm:three`. -/
theorem three (n : ℕ) (hn : 0 < n) :
    padicValRat 3 (coeff n) = multiplicity 3 ((2*(n/2)).choose (n/2)) := by
  rw [← final_val]
  apply (minimum_val 3 n (n/2) le_rfl _).2
  intro j hj hne
  let k := n/2
  have hk : k = n/2 := rfl
  have hm := monov (p:=3) (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero k)
    (Nat.factorial_dvd_factorial (show j ≤ k by omega))
  have hf := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3
    (show n-2*j ≠ 0 by omega)
  rw [final_val, val, ← hk]
  have hc := choose_val k
  by_cases he : n = 2*k
  · have hh := mono (3*k) (2*n-j-1) (by omega)
    rw [tripling] at hh
    omega
  · have hh := mono (3*k+2) (2*n-j-1) (by omega)
    rw [middle, tripling] at hh
    omega

end TreePrimes
