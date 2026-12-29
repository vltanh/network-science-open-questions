module

public import Band.Moments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

private theorem series (J : ℕ) : (∑ j ∈ range J, (1/2:ℝ)^j) ≤ 2 := by
  linarith [geom_sum_mul (1/2:ℝ) J, show 0 ≤ (1/2:ℝ)^J by positivity]

/-- A common sample bounds every occupied bin along paths of decreasing increments. See `lem:chain`. -/
theorem chaining {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (B : Ω → V → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (J : ℕ) (A : ℝ)
    (ha : 0 < A) (hr : ∀ o, Routes (B o) S J)
    (he : ∀ j < J, ∑ o, energy B S j o ≤ (Fintype.card Ω:ℝ)*A^6*(1/2)^j) :
    ∃ o, ∀ x : V, load (B o) (B o x) ≤ 4*A := by
  have htot : (∑ o, ∑ j ∈ range J, energy B S j o) ≤
      ∑ _o : Ω, 2*A^6 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ range J, (Fintype.card Ω:ℝ)*A^6*(1/2)^j :=
        sum_le_sum fun j hj => he j (mem_range.mp hj)
      _ ≤ (Fintype.card Ω:ℝ)*A^6*2 := by
        rw [← mul_sum]; gcongr; exact series J
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  obtain ⟨o,ho⟩ : ∃ o, (∑ j ∈ range J, energy B S j o) ≤ 2*A^6 := by
    by_contra! h
    exact htot.not_gt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i))
  refine ⟨o, fun x => ?_⟩
  obtain ⟨p,hp,heq⟩ := hr o x
  rw [heq]
  calc
    _ ≤ ∑ j ∈ range J, 2*A*(1/2)^j := by
      apply sum_le_sum
      intro j hj
      have h₁ : (2^j*link (B o) (p j))^6 ≤ energy B S j o :=
        single_le_sum (f := fun e => (2^j*link (B o) e)^6)
          (fun _ _ => by positivity) (hp j (mem_range.mp hj))
      have h₂ : energy B S j o ≤ ∑ i ∈ range J, energy B S i o :=
        single_le_sum (f := fun i => energy B S i o)
          (fun _ _ => sum_nonneg fun _ _ => by positivity) hj
      have h₃ : 2^j*link (B o) (p j) ≤ 2*A := by
        by_contra! h
        have h₄ := pow_lt_pow_left₀ h (by positivity) (show 6 ≠ 0 by decide)
        linarith [show 0 ≤ A^6 by positivity]
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h₃
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (series J) ha.le]

end Band
