module

public import BalancedExchange.Circuits

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}

theorem square_range (p : V → B) (S : Finset V) :
    0 ≤ square p S ∧ square p S ≤ (Fintype.card V : ℝ) ^ 2 := by
  constructor
  · unfold square
    positivity
  · have bound := total_count p S
    have total : (∑ i, (↑(#(S ∩ block p i)) : ℝ)) = ↑(#S) := by exact_mod_cast bound
    have le (i : B) (_ : i ∈ univ) :
        (↑(#(S ∩ block p i)) : ℝ)^2 ≤ (S.card : ℝ) * ↑(#(S ∩ block p i)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left))
        (Nat.cast_nonneg _)
    refine (sum_le_sum le).trans ?_
    rw [← Finset.mul_sum, total, sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _))

def bitsCost (L : Finset (Finset V)) (c : Finset V → ℕ) (h : V → B → ℕ) (p : V → B) : ℝ :=
  loadCost L (fun S => c S) (fun v i => h v i) p

def truncatedCost (L : Finset (Finset V)) (c : Finset V → ℕ) (h : V → B → ℕ) (p : V → B) : ℝ :=
  bitsCost L (fun S => c S / 2) (fun v i => h v i / 2) p

theorem integer_cost (L : Finset (Finset V)) (c : Finset V → ℕ) (h : V → B → ℕ)
    (p : V → B) : ∃ z : ℕ, bitsCost L c h p = z := by
  refine ⟨(∑ v, h v (p v)) + ∑ S ∈ L, c S * (∑ i, #(S ∩ block p i)^2), ?_⟩
  simp only [bitsCost, loadCost, energy, square, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

theorem bit_le (a : ℕ) : 0 ≤ (a:ℝ) - 2 * (↑(a / 2 : ℕ) : ℝ) ∧
    (a:ℝ) - 2 * (↑(a / 2 : ℕ) : ℝ) ≤ 1 := by
  have le : 2 * (↑(a / 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast (show 2 * (a / 2) ≤ a by omega)
  have ge : (a:ℝ) ≤ 2 * (↑(a / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show a ≤ 2 * (a / 2) + 1 by omega)
  constructor <;> linarith

theorem bit_bound (L : Finset (Finset V)) (c : Finset V → ℕ) (h : V → B → ℕ)
    (p : V → B) :
    let x := bitsCost L c h p - 2 * truncatedCost L c h p
    0 ≤ x ∧ x ≤ Fintype.card V + (#L : ℝ) * (Fintype.card V : ℝ)^2 := by
  let g (v : V) := (h v (p v) : ℝ) - 2 * (↑(h v (p v) / 2 : ℕ) : ℝ)
  let f (S : Finset V) := ((c S:ℝ) - 2 * (↑(c S / 2 : ℕ) : ℝ)) * square p S
  have eq : bitsCost L c h p - 2 * truncatedCost L c h p = (∑ v, g v) + ∑ S ∈ L, f S := by
    simp only [g, f, sub_mul, sum_sub_distrib, mul_assoc, ← Finset.mul_sum, bitsCost,
      truncatedCost, loadCost, energy]
    ring
  dsimp only
  rw [eq]
  have top : (∑ v, g v) ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun _ _ => (bit_le _).2
  have upper : (∑ S ∈ L, f S) ≤ ∑ _ ∈ L, (Fintype.card V:ℝ)^2 :=
    sum_le_sum fun S _ => (mul_le_of_le_one_left (square_range p S).1 (bit_le _).2).trans
      (square_range p S).2
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ] at top
  rw [sum_const, nsmul_eq_mul] at upper
  exact ⟨add_nonneg (sum_nonneg fun _ _ => (bit_le _).1)
    (sum_nonneg fun S _ => mul_nonneg (bit_le _).1 (square_range p S).1), add_le_add top upper⟩

end BalancedExchange
