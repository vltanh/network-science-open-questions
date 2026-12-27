module

public import SparseColours.Graph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-! Independent finite histories and elementary variance estimates. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {A B E : Type*} [Fintype A] [Fintype B]

theorem centered [Nonempty A] (f : A → ℝ) (c : ℝ) :
    avg (fun a => (c - f a)^2) = variance f + (c - avg f)^2 := by
  simp only [variance, sub_sq, avg_add, avg_sub, mul_avg, avg_const (A := A)]
  ring

theorem variance_nonneg [Nonempty A] (f : A → ℝ) : 0 ≤ variance f := by
  have h := avg_nonneg (fun a => sq_nonneg (avg f - f a))
  rw [centered, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact h

theorem jensen_sq [Nonempty A] (f : A → ℝ) : avg f ^ 2 ≤ avg (fun a => f a ^ 2) :=
  sub_nonneg.mp (variance_nonneg f)

theorem variance_factor (f : A × B → ℝ) :
    variance f = avg (fun a => variance fun b => f (a, b)) +
      variance (fun a => avg fun b => f (a, b)) := by
  have hp (g : A × B → ℝ) : avg g = avg (fun a => avg fun b => g (a,b)) := by
    simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.mul_sum,
      mul_inv_rev]
    ring
  unfold variance
  rw [hp, hp f, avg_sub]
  ring

theorem avg_equiv (g : A → ℝ) (e : B ≃ A) : avg g = avg (fun b => g (e b)) := by
  simp only [avg, Fintype.card_congr e, Equiv.sum_comp]

theorem variance_equiv (g : A → ℝ) (e : B ≃ A) :
    variance g = variance (fun b => g (e b)) := by
  unfold variance
  rw [avg_equiv _ e, avg_equiv g e]

theorem variance_offset [Nonempty A] (g : A → ℝ) (c : ℝ) :
    variance (fun a => c + g a) = variance g := by
  simp only [variance, add_sq, avg_add, mul_avg, avg_const (A := A)]
  ring

/-- Expected square cost of omitting the first draw, with the tail fixed. -/
theorem variance_omission [Nonempty A] [Nonempty B] (f : A × B → ℝ) (g : B → ℝ) :
    variance f ≤ avg (fun a => variance fun b => f (a, b)) +
      avg (fun b => avg fun a => (g b - f (a, b))^2) := by
  rw [variance_factor, avg_comm (fun b a => (g b - f (a, b))^2)]
  apply add_le_add_right
  let h := fun a => avg fun b => f (a,b)
  calc
    variance h ≤ avg (fun a => (avg g - h a)^2) := by
      rw [centered]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := avg_le fun a => by
      unfold h
      rw [← avg_sub]
      exact jensen_sq _

theorem total_succ {n : ℕ} (F : Multiset E → ℝ)
    (x : Multiset E) (ω : Fin (n+1) → E) :
    total F x ω = F x + total F (ω 0 ::ₘ x) (Fin.tail ω) := by
  rw [total, Fin.sum_univ_succ, history]
  simp only [Fin.cons_zero, Fin.cons_succ, total]

theorem total_prepend {n : ℕ} (F : Multiset E → ℝ) (x : Multiset E)
    (a : E) (ω : Fin n → E) :
    total F x ((Fin.consEquiv (fun _ : Fin (n+1) => E)) (a,ω)) =
      F x + total F (a ::ₘ x) ω := by
  change total F x (Fin.cons (α := fun _ => E) a ω) = _
  rw [total_succ]
  simp

theorem history_insert {n : ℕ} (e : E) (x : Multiset E) (ω : Fin n → E)
    (i : Fin (n+1)) : history (e ::ₘ x) ω i = e ::ₘ history x ω i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [history]
    · simp only [history, Fin.cons_succ]
      rw [Multiset.cons_swap, ih]

end

end SparseColours
