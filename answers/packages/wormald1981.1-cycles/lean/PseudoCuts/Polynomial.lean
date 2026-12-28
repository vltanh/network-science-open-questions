module

public import PseudoCuts.Mass

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

theorem choose_index {n J s : ℕ} (h : J ≤ s) (hs : 2 * s ≤ n) :
    n.choose J ≤ n.choose s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem absorb {n J s : ℕ} (h : J ≤ s) (hs : 2 * s ≤ n) :
    n ^ J ≤ (2 ^ J * J.factorial) * n.choose s := by
  have e := Nat.pow_sub_le_descFactorial n J
  rw [Nat.descFactorial_eq_factorial_mul_choose] at e
  calc
    _ ≤ (2 * (n + 1 - J)) ^ J := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (choose_index h hs)))

theorem absorb_square {a P Q n s x y : ℕ} (hn : 0 < n)
    (h : P + 2 * Q ≤ s) (hs : 2 * s ≤ n)
    (hx : n.choose s ^ 3 * x ^ 2 ≤ ((a + 1) * n) ^ P * y ^ 2) :
    n.choose s * n ^ Q * x ≤
      (2 ^ (P + 2 * Q) * (P + 2 * Q).factorial * (a + 1) ^ P) * y := by
  let J := P + 2 * Q
  let c := 2 ^ J * J.factorial * (a + 1) ^ P
  have pos : 0 < c := by unfold c; positivity
  have p : n ^ J ≤ (2 ^ J * J.factorial) * n.choose s := absorb h hs
  have z : n ^ P * (n.choose s * n ^ Q * x) ^ 2 ≤ n ^ P * (c * y) ^ 2 := by
    calc
      _ = n ^ J * (n.choose s ^ 2 * x ^ 2) := by
        unfold J
        rw [pow_add, mul_comm 2 Q, pow_mul]
        ring
      _ ≤ (2 ^ J * J.factorial * n.choose s) * (n.choose s ^ 2 * x ^ 2) :=
        Nat.mul_le_mul_right _ p
      _ = 2 ^ J * J.factorial * (n.choose s ^ 3 * x ^ 2) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hx).trans (by
        rw [mul_pow]
        calc
          _ = n ^ P * (c * y ^ 2) := by unfold c; ring
          _ ≤ _ := by
            rw [mul_pow]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left z (Nat.pow_pos hn))

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem uniform_power {x y P B T : ℕ} (hn : 0 < Fintype.card V)
    (hp : P = 4 * T + (2 * B + 1)) (hd : ∀ i, d i ≤ R) (t : ℕ) (ht : t ≤ T)
    (h : x ≤ R ^ (4 * t) * (total d + 1) ^ (2 * B + 1) * y) :
    x ≤ ((R + 1) * Fintype.card V) ^ P * y := by
  let z := (R + 1) * Fintype.card V
  have a : R ≤ z := by unfold z; nlinarith
  have b : total d + 1 ≤ z := by
    have e := sum_upper univ (f := d) fun i _ ↦ hd i
    rw [card_univ] at e
    unfold total z
    nlinarith
  rw [hp, pow_add]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    ((Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (show 0 < z by unfold z; positivity)
      (by omega))) (Nat.pow_le_pow_left b _)))

def exponent (B T : ℕ) : ℕ := 4 * T + (2 * B + 1)

def cutoff (B T : ℕ) : ℕ := exponent B T + 2 * (2 * T + 2)

def loss (R B T : ℕ) : ℕ := 2 ^ cutoff B T * (cutoff B T).factorial *
    (R + 1) ^ exponent B T

theorem fixed_small {B T : ℕ} (hb : Bound R B) (hd : ∀ i, 3 ≤ d i ∧ d i ≤ R)
    (hn : 0 < Fintype.card V)
    (hU : cutoff B T ≤ #U) (hs : 2 * #U ≤ Fintype.card V)
    (ht : total (degree H) ≤ 2 * T) :
    (Fintype.card V).choose #U * (Fintype.card V) ^ (2 * T + 2) * #(fixed d U H) ≤
      loss R B T * #(graphs d) := by
  by_cases he : fixed d U H = ∅
  · simp [he]
  obtain ⟨G, hg⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨h, rfl⟩ := mem_filter.mp hg
  rw [bridge_total (mem_graphs.mp h).1] at ht
  apply absorb_square (a := R) (P := exponent B T) hn hU hs
  exact uniform_power hn rfl (fun i ↦ (hd i).2) (crossing G U) (by omega) (fixed_square hb h hd U)

end PseudoCuts
