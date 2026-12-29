module

public import Band.Order

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

/-- Sixth moments on the links yield a layout with a uniform span bound. See `thm:layout`. -/
theorem layout {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) (A C : ℝ)
    (ha : 0 < A) (hc : 0 < C) (hr : ∀ o, Routes (B o) S J)
    (hs : ∀ j < J, ((S j).card : ℝ) ≤ C*256^j)
    (hm : ∀ j < J, ∀ e ∈ S j, C*(256:ℝ)^(2*j)*(∑ o, link (B o) e ^ 6) ≤
        (Fintype.card Ω : ℝ)*A^6) :
    ∃ o, Layout (B o) (4*A) := by
  suffices he : ∀ j < J, ∑ o, energy B S j o ≤ (Fintype.card Ω:ℝ)*A^6*(1/2)^j by
    obtain ⟨o,ho⟩ := chaining B S J A ha hr he
    exact ⟨o, ordering _ _ (by positivity) ho⟩
  intro j hj
  let N := (Fintype.card Ω:ℝ)*A^6
  have hn : 0 ≤ N := by unfold N; positivity
  have h₁ : C*256^(2*j) * (∑ e ∈ S j, ∑ o, link (B o) e ^ 6) ≤
      C*256^j * N := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _e ∈ S j, N := sum_le_sum fun e he => hm j hj e he
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hs j hj) hn
  unfold energy
  rw [sum_comm]
  simp_rw [mul_pow, ← mul_sum]
  apply le_of_mul_le_mul_left _ (show 0 < C*256^(2*j) by positivity)
  calc
    _ = ((2:ℝ)^j)^6 * (C*256^(2*j) * (∑ e ∈ S j, ∑ o, link (B o) e ^ 6)) := by ring
    _ ≤ ((2:ℝ)^j)^6 * (C*256^j*N) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = C*N*((2:ℝ)^6*256)^j := by rw [mul_pow, ← pow_mul, Nat.mul_comm j 6, pow_mul]; ring
    _ ≤ C*N*((256:ℝ)^2*(1/2))^j := by gcongr _ * ?_ ^ j; norm_num
    _ = _ := by unfold N; rw [mul_pow, pow_mul]; ring

end Band
