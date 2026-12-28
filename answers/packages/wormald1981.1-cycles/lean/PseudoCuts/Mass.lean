module

public import PseudoCuts.Split
public import PseudoCuts.Local
public import Mathlib.Data.Nat.Choose.Vandermonde
@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem vandermonde_term (a b x y : ℕ) :
    a.choose x * b.choose y ≤ (a + b).choose (x + y) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ ↦ a.choose ij.1 * b.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) (show (x,y) ∈ antidiagonal (x + y) from mem_antidiagonal.mpr rfl)

theorem choose_three {n s a b : ℕ} (hs : s ≤ n) (ha : 3 * s ≤ a) (hb : 3 * (n - s) ≤ b) :
    n.choose s ^ 3 ≤ (a + b).choose a := by
  have p : n.choose s ^ 3 ≤ (n + n + n).choose (s + s + s) := by
    rw [pow_succ _ 2, sq]
    exact (Nat.mul_le_mul_right _ (vandermonde_term n n s s)).trans (vandermonde_term _ _ _ _)
  let r := a - 3 * s
  let t := a + b - (n + n + n)
  have hr : r ≤ t := by unfold r t; omega
  have q := (Nat.mul_le_mul p (show 1 ≤ t.choose r from Nat.choose_pos hr)).trans
    (vandermonde_term _ _ _ _)
  rwa [mul_one, show n + n + n + t = a + b by unfold t; omega,
    show s + s + s + r = a by unfold r; omega] at q

theorem factorial_cut (lo : ∀ i, 3 ≤ degree G i) (U : Finset V) :
    (Fintype.card V).choose #U ^ 3 *
      ((internal G U).factorial * (internal G Uᶜ).factorial) ≤ (total (degree G)).factorial := by
  let a := ∑ i ∈ U, degree G i
  let b := ∑ i ∈ Uᶜ, degree G i
  have ha : 3 * #U ≤ a := (mul_comm _ _).le.trans (sum_lower U fun i _ ↦ lo i)
  have hb : 3 * (Fintype.card V - #U) ≤ b := by
    rw [← card_compl, mul_comm]
    exact sum_lower Uᶜ fun i _ ↦ lo i
  have x : internal G U ≤ a := (Nat.le_add_right _ _).trans_eq (add_volume G U)
  have y : internal G Uᶜ ≤ b := (Nat.le_add_right _ _).trans_eq (add_volume G Uᶜ)
  have e : total (degree G) = a + b := (sum_add_sum_compl U _).symm
  rw [e]
  refine (Nat.mul_le_mul (choose_three (card_le_univ U) ha hb)
    (Nat.mul_le_mul (Nat.factorial_le x) (Nat.factorial_le y))).trans_eq ?_
  rw [← mul_assoc, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b), Nat.add_sub_cancel_left]

def Bound (R B : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, d i ≤ R) → Even (total d) →
    (total d).factorial ≤ (total d + 1) * scaled d ^ 2 ∧
    scaled d ^ 2 ≤ (total d + 1) ^ B * (total d).factorial

theorem inside_scale {B : ℕ} (hb : Bound R B) (h : Valid G) (hi : ∀ i, degree G i ≤ R)
    (U : Finset V) :
    scaled (degree (inside G U)) ^ 2 ≤
      (total (degree G) + 1) ^ B * (internal G U).factorial := by
  have a : degree (inside G U) ≤ degree G := by
    apply degree_mono
    intro i j
    unfold inside
    split <;> simp
  have b := (hb _ (fun i ↦ (a i).trans (hi i)) (total_even (inside_valid h U))).2
  have c : total (degree (inside G U)) ≤ total (degree G) := sum_le_sum fun i _ ↦ a i
  rw [← inside_total]
  exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right c 1) _))

theorem fixed_square {B : ℕ} (hb : Bound R B) (h : G ∈ graphs d)
    (hd : ∀ i, 3 ≤ d i ∧ d i ≤ R) (U : Finset V) :
    (Fintype.card V).choose #U ^ 3 * #(fixed d U (bridge G U)) ^ 2 ≤
      R ^ (4 * crossing G U) * (total d + 1) ^ (2 * B + 1) * #(graphs d) ^ 2 := by
  have p := split_scaled h (fun i ↦ (hd i).2) U
  obtain ⟨v, rfl⟩ := mem_graphs.mp h
  have l := (hb _ (fun i ↦ (hd i).2) (total_even v)).1
  have a := inside_scale hb v (fun i ↦ (hd i).2) U
  have b := inside_scale hb v (fun i ↦ (hd i).2) Uᶜ
  have x := factorial_cut (fun i ↦ (hd i).1) U
  let N := total (degree G)
  let L := (Fintype.card V).choose #U
  let m := R ^ (2 * crossing G U)
  have pos : 0 < coeff (degree G) := prod_pos fun _ _ ↦ Nat.factorial_pos _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := 2))
  rw [mul_assoc, ← mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p 2)).trans ?_
  rw [mul_pow, mul_pow (scaled _)]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul a b))).trans ?_
  calc
    _ = (m ^ 2 * (N + 1) ^ B * (N + 1) ^ B) *
        (L ^ 3 * ((internal G U).factorial * (internal G Uᶜ).factorial)) := by
      unfold m N L
      ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (x.trans l)).trans_eq (by
      unfold m N scaled
      rw [show 4 * crossing G U = 2 * crossing G U * 2 by ring,
        pow_mul, show 2 * B + 1 = B + B + 1 by omega, pow_add _ _ 1, pow_add]
      ring)

end PseudoCuts
