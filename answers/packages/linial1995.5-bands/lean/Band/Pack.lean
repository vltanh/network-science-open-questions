module

public import Band.Saving

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

/-- Reversing an order makes at least half of the chosen neighbors earlier. See `lem:orientation`. -/
theorem orientation (near : Fin 6 → Fin 6)
    (hn : ∀ i, near i ≠ i) :
    3 ≤ (univ.filter (fun i => near i < i)).card ∨
    3 ≤ (univ.filter (fun i => i < near i)).card := by
  let a := univ.filter (fun i => near i < i)
  let b := univ.filter (fun i => i < near i)
  have h : a ∪ b = univ := by
    ext i
    simpa [a,b] using lt_or_gt_of_ne (hn i)
  have hh := card_union_le a b
  rw [h, card_univ, Fintype.card_fin] at hh
  change 3 ≤ a.card ∨ 3 ≤ b.card
  omega

/-- Summing tuple weights successively costs at most the uniform row bound per step. See `lem:packing`. -/
theorem packing {V : Type} [Fintype V] (w : List V → V → ℝ) (b : ℝ)
    (hw : ∀ p x, 0 ≤ w p x) (hb : 0 ≤ b) (hs : ∀ p, ∑ x, w p x ≤ b)
    (k : ℕ) (p : List V) : (∑ x : Fin k → V, cost w p x) ≤ b^k := by
  induction k generalizing p with
  | zero => simp [cost]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp,
      Fintype.sum_prod_type]
    calc
      _ = ∑ i, w p i * ∑ x : Fin k → V, cost w (i :: p) x := by
        simp [mul_sum, cost, Fin.consEquiv]
      _ ≤ ∑ i, w p i * b^k := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ih _) (hw _ _)
      _ ≤ _ := by rw [← sum_mul, pow_succ']; gcongr; exact hs _

end Band
