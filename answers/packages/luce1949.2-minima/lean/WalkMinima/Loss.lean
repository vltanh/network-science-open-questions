module

public import WalkMinima.Formula

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem walk_one (G : SimpleGraph V) (i j : V) :
    walks G 1 i j = if G.Adj i j then 1 else 0 := by
  rw [walks, pow_one, SimpleGraph.adjMatrix_apply]

theorem walk_le (G : SimpleGraph V) (t : ℕ) (i j : V) :
    walks G (t + 1) i j ≤ (Fintype.card V : ℤ) ^ t := by
  induction t generalizing i with
  | zero => rw [zero_add, walk_one, pow_zero]; split <;> omega
  | succ t ih =>
    rw [split_step, pow_succ']
    apply le_trans (sub_le_self _ (sum_nonneg (fun z _ => nonneg _ _ _ _)))
    simpa only [card_univ, nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun z => walks G (t + 1) z j) _ (fun z _ => ih z)

theorem row_bound (G : SimpleGraph V) (t : ℕ) (i j : V) :
    walks G (t + 2) i j ≤ ((Fintype.card V : ℤ) - size G i) * (Fintype.card V : ℤ) ^ t := by
  rw [step, sub_mul]
  have h : ((Fintype.card V : ℤ) * (Fintype.card V : ℤ) ^ t -
      size G i * (Fintype.card V : ℤ) ^ t) =
      ∑ z, if G.Adj i z then (Fintype.card V : ℤ) ^ t else 0 := by
    let x := (Fintype.card V : ℤ) ^ t
    change (Fintype.card V : ℤ) * x - size G i * x = _
    have l : (Fintype.card V : ℤ) * x = ∑ _ : V, x := by simp
    have r : size G i * x = ∑ _ ∈ part G i, x := by simp [size]
    rw [l, r, part, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases a : G.Adj i z <;> simp [a, x]
  rw [h]
  exact sum_le_sum fun z _ => by split; exact walk_le G t z j; exact le_rfl

theorem swap_forbidden (G : SimpleGraph V) (f : V → ℤ) :
    ∑ i, ∑ z ∈ part G i, f z = ∑ z, size G z * f z := by
  simp only [part, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [G.adj_comm _ z]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-- Shortfall of a column sum at length t+1 from the all-ones power. -/
def loss (G : SimpleGraph V) (t : ℕ) (j : V) : ℤ :=
  (Fintype.card V : ℤ) ^ (t + 1) - ∑ z, walks G (t + 1) z j

theorem loss_zero (G : SimpleGraph V) (j : V) : loss G 0 j = size G j := by
  have h : (Fintype.card V : ℤ) = ∑ _ : V, (1 : ℤ) := by simp
  rw [loss, zero_add, pow_one, h, ← sum_sub_distrib]
  have e : size G j = ∑ _ ∈ part G j, (1 : ℤ) := by simp [size]
  rw [e, part, sum_filter]
  apply sum_congr rfl
  intro z _
  rw [walk_one, G.adj_comm z j]
  by_cases a : G.Adj j z <;> simp [a]

theorem loss_step (G : SimpleGraph V) (t : ℕ) (j : V) :
    loss G (t + 1) j = Fintype.card V * loss G t j + ∑ z, size G z * walks G (t + 1) z j := by
  unfold loss
  simp_rw [split_step G (t + 1)]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, swap_forbidden,
    pow_succ' _ (t + 1)]
  ring

theorem sum_deficit (G : SimpleGraph V) (t : ℕ) (j : V) :
    (∑ z, ((Fintype.card V : ℤ) ^ t - walks G (t + 1) z j)) = loss G t j := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, loss, pow_succ']

theorem loss_sandwich (G : SimpleGraph V) (t : ℕ) (j : V) {D : ℤ}
    (cap : ∀ i, size G i ≤ D) :
    let N : ℤ := Fintype.card V
    let c := N * loss G t j + total G * N ^ t
    c - D * loss G t j ≤ loss G (t + 1) j ∧ loss G (t + 1) j ≤ c := by
  let N : ℤ := Fintype.card V
  have upper : (∑ z, size G z * walks G (t + 1) z j) ≤ total G * N ^ t := by
    rw [total, sum_mul]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (walk_le _ _ _ _)
      (le_trans (by decide : (0 : ℤ) ≤ 1) (one_le G z))
  have lower : total G * N ^ t - (∑ z, size G z * walks G (t + 1) z j) ≤ D * loss G t j := by
    rw [total, sum_mul, ← sum_sub_distrib, ← sum_deficit, mul_sum]
    apply sum_le_sum
    intro z _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (cap z) (sub_nonneg.mpr (walk_le G t z j))
  dsimp only
  rw [loss_step]
  unfold N at *
  constructor <;> linarith only [lower, upper]

end WalkMinima
