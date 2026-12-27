module

public import SpectralMatching.Involution

@[expose] public section

open Finset

namespace SpectralMatching.Switching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {σ τ : V → V} {F : Finset V} {x y z : V}

theorem walk_nonneg (hp : ∀ a b, 0 ≤ P a b) (σ : V → V) (n : ℕ)
    (F : Finset V) (x z : V) : 0 ≤ bridge P σ n F x z := by
  induction n generalizing F x with
  | zero =>
    rw [bridge]
    split
    · exact zero_le_one
    · exact le_rfl
  | succ n ih =>
    rw [bridge]
    split
    · exact le_rfl
    · exact sum_nonneg fun w _ => mul_nonneg (hp _ _) (ih _ w)

theorem blocked (n : ℕ) (hx : x ∈ F) : bridge P σ n F x z = 0 := by
  cases n <;> simp [bridge, hx]

theorem forbidden_end (n : ℕ) (hz : z ∈ F) : bridge P σ n F x z = 0 := by
  induction n generalizing F x with
  | zero =>
    by_cases h : x = z <;> simp [bridge, h, hz]
  | succ n ih =>
    rw [bridge]
    split
    · rfl
    · exact sum_eq_zero fun w _ => mul_eq_zero_of_right _ (ih (by simp [hz]))

theorem no_return (n : ℕ) : bridge P σ (n+1) F x x = 0 := by
  rw [bridge]
  split
  · rfl
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (forbidden_end _ (by simp))

theorem agree (n : ℕ) (h : ∀ a ∉ F, σ a = τ a) : bridge P σ n F x z = bridge P τ n F x z := by
  induction n generalizing F x with
  | zero => simp [bridge]
  | succ n ih =>
    by_cases hx : x ∈ F
    · rw [blocked _ hx, blocked _ hx]
    rw [bridge, bridge, ite_eq_right hx, ite_eq_right hx, h x hx]
    refine sum_congr rfl ?_
    intro a _
    by_cases ha : a ∈ F
    · have ha' : a ∈ insert x (insert (τ x) F) := by simp [ha]
      rw [blocked _ ha', blocked _ ha', mul_zero, mul_zero]
    have he : ∀ b ∉ insert x (insert (τ x) F), σ b = τ b := by
      intro b hb
      exact h b (fun hbf => hb (by simp [hbf]))
    rw [h a ha, ih he]

/-- Removing the initial pair leaves the same walks if its other endpoint is forbidden. -/
theorem detach (hi : Function.Involutive σ) (hxy : y ≠ x) (h : σ x = y) (n : ℕ) :
    bridge P σ n F y z = bridge P (toggle x y σ) n (insert x F) y z := by
  have hyx : σ y = x := h ▸ hi x
  cases n with
  | zero => simp [bridge, hxy]
  | succ n =>
    simp only [bridge, toggle_right hxy, h, hyx, mem_insert, hxy, false_or, insert_idem]
    by_cases hy : y ∈ F
    · simp [hy]
    rw [ite_eq_right hy, ite_eq_right hy]
    have he : ∀ b ∉ insert y (insert x F), σ b = toggle x y σ b := by
      intro b hb
      simp only [mem_insert, not_or] at hb
      exact (toggle_other hb.2.1 hb.1).symm
    refine sum_congr rfl ?_
    intro a _
    by_cases ha : a ∈ insert y (insert x F)
    · rw [blocked _ ha, blocked _ ha, mul_zero, mul_zero]
    rw [he a ha, agree n he]

theorem from_fixed (hi : Function.Involutive σ) (hf : σ x = x) (hx : x ∉ F) (n : ℕ) :
    bridge P σ (n+1) F x z =
      ∑ y, P x y * bridge P σ n (insert x F) (σ y) z := by
  let e : V ≃ V := ⟨σ, σ, hi, hi⟩
  rw [bridge, ite_eq_right hx, hf, insert_idem, ← e.sum_comp]
  refine sum_congr rfl ?_
  intro y _
  change P x (σ (σ y)) * _ = _
  rw [hi y]
  rfl

end SpectralMatching.Switching
