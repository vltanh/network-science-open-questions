module

public import StrictExchange.Grid

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {P B : Type} [Fintype P]

abbrev width (P : Type) [Fintype P] : ℤ := Fintype.card (Slot P)
abbrev ports (P : Type) [Fintype P] : ℤ := Fintype.card P

def spot (A D : Grid P B) (w i j : Slot P) :=
  bit (A w w ≠ A i j) + bit (A w w ≠ D j i)

/-- Total disagreements of horizontal terminals against all sites. -/
def charge (A D : Grid P B) : ℤ :=
  ∑ p : P, ∑ i, ∑ j, spot A D (port p) i j

omit [Fintype P] in
theorem via_cycle (f : Slot P → B) (u v : Slot P) :
    bit (f u ≠ f v) ≤ bit (varies f) := bit_imp fun ne => ⟨_,_,ne⟩

omit [Fintype P] in
theorem path_bound (A D : Grid P B) (w i j : Slot P) :
    spot A D w i j ≤
      2 * (bit (varies (A w)) + gap A D w j + bit (varies (D j))) + gap A D i j := by
  unfold spot gap
  have a := via_cycle (A w) w j
  have b := via_cycle (D j) w i
  have e := bit_diff (A w w) (A w j) (D j i)
  have f := bit_diff (A w j) (D j w) (D j i)
  have g := bit_diff (A w w) (D j i) (A i j)
  rw [bit_sym (D j i) (A i j)] at g
  omega

theorem sum_path (A D : Grid P B) (w : Slot P) :
    (∑ i, ∑ j, spot A D w i j) ≤
      2 * (width P)^2 * bit (varies (A w)) +
      2 * width P * (∑ j, gap A D w j) + 2 * width P * lines D + defects A D := by
  have bound := sum_le_sum fun i (_ : i ∈ univ) =>
    sum_le_sum fun j (_ : j ∈ univ) => path_bound A D w i j
  refine bound.trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    width, lines, defects]
  ring

theorem port_sum (f : Slot P → ℤ) (nn : ∀ i, 0 ≤ f i) :
    (∑ p : P, f (port p)) ≤ ∑ i, f i := by
  rw [← sum_image port_inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn i

theorem charge_bound (A D : Grid P B) :
    charge A D ≤ 2 * (width P)^2 * lines A + 2 * width P * defects A D +
      2 * width P * ports P * lines D + ports P * defects A D := by
  have bound := sum_le_sum fun p (_ : p ∈ univ) => sum_path A D (port p)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at bound
  have a := port_sum (fun w => bit (varies (A w))) (fun _ => bit_nn _)
  have b := port_sum (fun w => ∑ j, gap A D w j) (fun _ => sum_nonneg fun _ _ => gap_nn ..)
  have step := add_le_add (mul_le_mul_of_nonneg_left a (show 0 ≤ 2 * (width P)^2 by positivity))
    (mul_le_mul_of_nonneg_left b (show 0 ≤ 2 * width P by unfold width; positivity))
  unfold charge lines defects ports
  unfold lines defects at bound
  linarith only [bound, step]

/-- Compare each terminal label with every vertex of its group,
    first along its own cycle and then in the other direction.
    See `lem:paths`. -/
theorem total_charge (A D : Grid P B) :
    charge A D + charge D A ≤
      (2 * width P ^ 2 + 2 * width P * ports P) * (lines A + lines D) +
      (4 * width P + 2 * ports P) * defects A D := by
  have b := charge_bound D A
  rw [defects_swap] at b
  linarith only [charge_bound A D, b]

end StrictExchange
end
