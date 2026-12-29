module

public import Critical.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Critical

variable {V : Type} [Fintype V]

private lemma sqSum (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ)+1)^2 = (n : ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ, h]
    push_cast
    ring

/-- Probability of equality for entries in independent rows. See `lem:pair`. -/
theorem equalPair (B : ℕ) :
    (∑ i ∈ range (B+1), (2*((i : ℝ)+1)/(((B : ℝ)+1)*((B : ℝ)+2)))^2) =
      2*(2*(B : ℝ)+3)/(3*((B : ℝ)+1)*((B : ℝ)+2)) := by
  simp_rw [div_pow, mul_pow, div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, sqSum]
  push_cast
  field_simp
  ring

/-- Probability of a set with uniformly small fibres. See `lem:fibres`. -/
theorem fibres (X Y : Type) [Fintype X] [Fintype Y] (g : X → Y)
    (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (r : ℝ) (N : ℕ)
    (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y ≤ 1) (hr : 0 ≤ r)
    (hp : ∀ x ∈ S, p x ≤ r * q (g x))
    (hn : ∀ y, #(S.filter fun x => g x = y) ≤ N) :
    ∑ x ∈ S, p x ≤ N * r := by
  rw [← sum_fiberwise S g p]
  calc
    _ ≤ ∑ y, (N : ℝ) * (r * q y) := by
      refine sum_le_sum fun y _ => ?_
      calc
        _ ≤ ∑ _x ∈ S.filter (fun x => g x = y), r * q y := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨h, rfl⟩ := mem_filter.mp hx
          exact hp x h
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn y) (mul_nonneg hr (hq y))
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hs

end Critical
