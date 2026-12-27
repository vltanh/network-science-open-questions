module

public import StrictExchange.Counts

@[expose] public section
open Finset
namespace StrictExchange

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

variable {E B : Type}

theorem extend_names (e r : E → B) (eq : ∀ u v, r u = r v ↔ e u = e v)
    (A : Finset E) : ∃ σ : Equiv.Perm B, ∀ v ∈ A, e v = σ (r v) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert u A hu ih =>
    obtain ⟨σ, ok⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ (r u)) (e u)), fun v hv => ?_⟩
    rcases mem_insert.mp hv with rfl | mem
    · simp
    by_cases same : r u = r v
    · rw [← (eq u v).mp same, ← same]
      simp
    · have ne := (eq u v).not.mp same
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (show σ (r v) ≠ σ (r u) from fun e => same (σ.injective e.symm))
        (by rw [← ok v mem]; exact Ne.symm ne)]
      exact ok _ mem

end StrictExchange
