module

public import HakimiCircuits.Absolute

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m D : ℕ}

theorem wide_digon (D : ℕ) (large : 12 ≤ D) : 9*(digon D+2) < 8*peak D := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases h : D ≤ 14
    · interval_cases D <;> decide
    let a := D-3
    have ha : 12 ≤ a := by unfold a; omega
    have he : D = a+3 := by unfold a; omega
    have h₁ := ih a (by omega) ha
    have hb : 3*a+3 ≤ 2*(digon a+2) := by
      nlinarith [double_digon a]
    rw [he,digon_add,show digon 3=3 by rfl,peak_three (by omega)]
    omega

theorem mass_extend (hg : Undirected A) (top : ∀ i ∈ V, i < v) :
    mass A (insert v V) = row A V v + mass A V := by
  have hv : v ∉ V := fun h => lt_irrefl _ (top v h)
  have hm := hg.cost (mem_insert_self v V)
  rw [← hg.own (mem_insert_self v V),erase_insert hv] at hm
  exact hm.symm

theorem degree_cap (hg : Undirected A) (top : ∀ i ∈ V, i < v)
    (high : 8*peak (mass A (insert v V)) ≤ 9*circuits A (insert v V)) :
    row A V v ≤ 11 := by
  by_contra! h
  have h₁ := wide_digon _ h
  rw [circuits_insert A top,mass_extend hg top] at high
  have hu := peak_super (row A V v) (mass A V)
  have he := circuit_peak hg V
  have hw := vertex_peak hg V (A v)
  change around A V (A v) ≤ digon (row A V v) * _ at hw
  have hm := Nat.mul_le_mul_right (peak (mass A V)) h₁.le
  rw [mul_assoc,add_mul,mul_assoc] at hm
  omega

theorem around_control {w : ℕ → ℕ} {a b : ℕ} (one : a ≤ b)
    (hp : ∀ i ∈ V, ∀ j ∈ V, i < j → 0 < w i → 0 < w j → a * paths A V i j ≤ b) :
    a * around A V w ≤ digon (V.sum w) * b := by
  rw [← pair_count V w,add_mul]
  unfold around quadratic
  rw [mul_add]
  refine Nat.add_le_add (by rw [mul_comm]; exact Nat.mul_le_mul_left _ one) ?_
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases h : i < j
  · by_cases hu : w i = 0
    · simp [hu]
    by_cases hv : w j = 0
    · simp [hv]
    simp only [ordered,precedes,h,ite_true,one_mul]
    rw [mul_comm _ b,← mul_assoc,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (hp i hi j hj h (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)))
  · simp [ordered,h]

theorem pair_factor (D : ℕ) (lo : 3 ≤ D) (hi : D ≤ 11) :
    let a := if D ≤ 5 then 9 else 5
    9*(2*a+2*digon D) ≤ a * (8*peak D) := by
  interval_cases D <;> decide

theorem large_pair (hg : Undirected A) (top : ∀ i ∈ V, i < v)
    (high : 8*peak (mass A (insert v V)) ≤ 9*circuits A (insert v V))
    (size : 5 ≤ mass A V) (lower : 3 ≤ row A V v) :
    ∃ i ∈ V, ∃ j ∈ V, i<j ∧ 0<A v i ∧ 0<A v j ∧
       2 * peak (mass A V) < (if row A V v ≤ 5 then 9 else 5) * paths A V i j := by
  let a := if row A V v ≤ 5 then 9 else 5
  have ha : 1 ≤ a ∧ a ≤ 9 := by unfold a; split <;> decide
  have hu := degree_cap hg top high
  have hd := pair_factor _ lower hu
  change 9*(2*a+2*digon (row A V v)) ≤ a * (8*peak (row A V v)) at hd
  have he := peak_ge (mass A V)
  by_contra! h
  have hp := around_control (A:=A) (V:=V) (w:=A v) (a:=a) (b:=2 * peak (mass A V))
    (by omega) (by
      intro i hi j hj hj' hv hw
      exact h i hi j hj hj' hv hw)
  change a*around A V (A v) ≤ digon (row A V v) * _ at hp
  rw [circuits_insert A top,mass_extend hg top] at high
  have H := le_trans (Nat.mul_le_mul_left 8 (peak_super (row A V v) (mass A V))) high
  have H' := Nat.mul_le_mul_left a H
  have Y := Nat.mul_le_mul_right (peak (mass A V)) hd
  have Y' := Nat.mul_le_mul_left a (circuit_peak hg V)
  nlinarith only [ha.left,H',Y,Y',hp]

theorem five_threes (m : ℕ) (hm : 2 ≤ m) : peak (m + 15) = 243 * peak m := by
  have he : m+15=m+3+3+3+3+3 := by omega
  rw [he,peak_three (by omega),peak_three (by omega),peak_three (by omega),
    peak_three (by omega),peak_three hm]
  omega

theorem run_band (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 10 ≤ mass A V)
    (high : 8 * peak (mass A V + 15) ≤ 9 * (15 + circuits A V + 243 * paths A V s t)) :
    Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
      9 * paths A V s t = 8 * peak (mass A V)) := by
  rw [five_threes _ (by omega)] at high
  have h₁ := circuit_peak hg V
  have h₂ := peak_ge (mass A V)
  exact path_band_aux hg hs ht (by omega) (by omega)

end HakimiCircuits
