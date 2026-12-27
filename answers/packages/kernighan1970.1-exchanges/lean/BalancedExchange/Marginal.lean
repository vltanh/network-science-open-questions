module

public import BalancedExchange.Realize

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

abbrev blank (p : V → Option B) (S : Finset V) := countAt p S none

def squares (x : B → ℤ) : ℤ := ∑ i, x i ^ 2

theorem count_total (p : V → Option B) (S : Finset V) :
    blank p S + ∑ i, tally p S i = #S := by
  have eq : ∑ i, countAt p S i = (#S : ℤ) := by
    simp only [count_sum]
    rw [sum_comm]
    simp [tick]
  rw [Fintype.sum_option] at eq
  exact eq

theorem square_parts (p : V → Option B) (S : Finset V) :
    square p S = (↑(blank p S ^ 2 + squares (tally p S)) : ℝ) := by
  rw [square, Fintype.sum_option]
  simp only [squares, tally, blank, countAt, Int.cast_sum, Int.cast_add,
    Int.cast_pow, Int.cast_natCast]

omit [DecidableEq B] in
theorem support_line {x y : B → ℤ} {l : ℤ} (ok : ∀ i, l ≤ x i ∧ x i ≤ l + 1) :
    squares x - squares y ≤ (2*l+1) * ((∑ i, x i) - ∑ i, y i) := by
  rw [squares, squares, ← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have py : 0 ≤ (y i - l) * (y i - l - 1) := by
    by_cases h : y i ≤ l
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hx := ok i
  have px : (x i - l) * (x i - l - 1) = 0 := by
    rw [mul_eq_zero]
    omega
  linarith

theorem equi_min [Nonempty B] (good : Equitable p S) {y : B → ℤ}
    (same : ∑ i, tally p S i = ∑ i, y i) : squares (tally p S) ≤ squares y := by
  obtain ⟨i, lo⟩ := getLow p S
  have bound := support_line (x := tally p S) (y := y) (l := tally p S i)
    fun t => ⟨lo t, good t i⟩
  rw [same] at bound
  omega

def change (x : B → ℤ) (i : B) (d : ℤ) (t : B) := x t + if i = t then d else 0

theorem change_sum (x : B → ℤ) (i : B) (d : ℤ) :
    (∑ t, change x i d t) = (∑ t, x t) + d := by
  simp [change, sum_add_distrib]

theorem change_square (x : B → ℤ) (i : B) (d : ℤ) :
    squares (change x i d) = squares x + 2 * x i * d + d^2 := by
  have h (t : B) : change x i d t ^ 2 = x t ^ 2 + if i = t then 2*x i*d+d^2 else 0 := by
    by_cases e : i = t
    · simp [change, e]; ring
    · simp [change, e]
  simp only [squares, h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  ring

def value (p : V → Option B) (S : Finset V) : ℤ :=
  blank p S ^ 2 + squares (tally p S)

def rate (x l h d : ℤ) : ℤ :=
  if 0 ≤ d then 2*(x-l-1)*d else 2*(x-h+1)*d

theorem rate_bound (ok : Equitable p S) (lo : Low p S i) (hi : High p S j) (q : V → Option B) :
    value p S - value q S ≤
      rate (blank p S) (tally p S i) (tally p S j) (blank p S - blank q S) := by
  have a := count_total p S
  have b := count_total q S
  have diff : (∑ t, tally p S t) - ∑ t, tally q S t = -(blank p S - blank q S) := by omega
  unfold rate value
  split
  next h =>
    have le := support_line (x := tally p S) (y := tally q S) (l := tally p S i)
      fun t => ⟨lo t, ok t i⟩
    rw [diff] at le
    by_cases eq : blank p S = blank q S
    · rw [eq] at le ⊢
      linarith
    have one := mul_nonneg h (show 0 ≤ blank p S - blank q S - 1 by omega)
    linarith
  next h =>
    have le := support_line (x := tally p S) (y := tally q S) (l := tally p S j - 1)
      fun t => by
        have a := ok j t
        have b := hi t
        unfold tally at *
        omega
    rw [diff] at le
    have one := mul_nonneg (show 0 ≤ blank q S - blank p S by omega)
      (show 0 ≤ blank q S - blank p S - 1 by omega)
    linarith

end BalancedExchange
