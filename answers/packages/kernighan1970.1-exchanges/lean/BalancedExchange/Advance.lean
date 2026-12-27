module

public import BalancedExchange.Fill

@[expose] public section
open Finset
namespace BalancedExchange

variable {q : ℕ}

/-- Cyclic successor on a finite interval. -/
def advance (q : ℕ) : Equiv.Perm (Fin q) where
  toFun i := ⟨if i.val + 1 < q then i.val + 1 else 0, by split <;> omega⟩
  invFun i := ⟨if i.val = 0 then q - 1 else i.val - 1, by split <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp only; split_ifs <;> first | omega | contradiction
  right_inv i := by apply Fin.ext; dsimp only; split_ifs <;> omega

theorem advance_val (i : Fin q) :
    (advance q i).val = if i.val + 1 < q then i.val + 1 else 0 := rfl

theorem advance_ne (h : 2 ≤ q) (i : Fin q) : advance q i ≠ i := by
  intro eq
  have := congrArg Fin.val eq
  rw [advance_val] at this
  split at this <;> omega

theorem cycle_all {P : Fin q → Prop} (step : ∀ i, P i → P (advance q i))
    (i : Fin q) (hi : P i) (j : Fin q) : P j := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q _ =>
    have upward (a b : Fin (q+1)) (pa : P a) (ab : a.val ≤ b.val) : P b := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ab
      clear ab
      induction t generalizing b with
      | zero =>
        rw [show b = a by apply Fin.ext; omega]
        exact pa
      | succ t ih =>
        let c : Fin (q+1) := ⟨a.val + t, by omega⟩
        have next : advance (q+1) c = b := by
          apply Fin.ext
          rw [advance_val, ite_eq_left (by dsimp [c]; omega)]
          dsimp [c]
          omega
        rw [← next]
        exact step c (ih c rfl)
    have first := step (Fin.last q) (upward i (Fin.last q) hi (by simp; omega))
    have back : advance (q+1) (Fin.last q) = 0 := by apply Fin.ext; simp [advance_val]
    rw [back] at first
    exact upward 0 j first (by simp)

end BalancedExchange
