module

public import CycleExpansion.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleExpansion

/-- Turn a factorial tail into uniform exponential moments. See `thm:exponential`. -/
theorem exponential {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (N : Ω → ℕ)
    (D : ℕ) (C x : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hd : 0 < D)
    (hc : 0 ≤ C) (hx : 1 ≤ x) (ht : packingTail p N D C) :
    (∑ ω, p ω * x^(N ω)) ≤ x^D * Real.exp (C*x^D) := by
  have hx' : 0 ≤ x := by linarith
  let T := (∑ ω, N ω) + 1
  let f (ω : Ω) (j : ℕ) := (if D*j ≤ N ω then p ω else 0) * (x^D)^j
  have hbound (ω : Ω) : p ω * x^(N ω) ≤ x^D * ∑ j ∈ range T, f ω j := by
    let j := N ω / D
    have ht' : j ∈ range T := by
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      exact (Nat.div_le_self _ _).trans
        (single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ ω))
    have hle : f ω j ≤ ∑ i ∈ range T, f ω i := by
      refine single_le_sum ?_ ht'
      intro i _
      unfold f
      have := hp ω
      split <;> positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (pow_nonneg hx' _))
    have hj : D*j ≤ N ω := Nat.mul_div_le _ _
    rw [show f ω j = p ω * (x^D)^j from by simp [f, hj], mul_left_comm,
      ← pow_succ', ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (Nat.lt_mul_div_succ (N ω) hd).le) (hp ω)
  refine (sum_le_sum (s := univ) (fun ω _ => hbound ω)).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx' _)
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := C*x^D) (by positivity) T)
  refine sum_le_sum fun j _ => ?_
  unfold f
  rw [← sum_mul, mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (ht j) (by positivity)

/-- Bound the high degrees in the occurrence expansion. See `lem:omitted`. -/
theorem omitted {I : Type} (s : Finset I) (z : I → ℂ) (L : ℕ) (x : ℝ)
    (hx : 1 ≤ x) (hz : ∀ i ∈ s, ‖z i - 1‖ ≤ x) :
    ‖(∏ i ∈ s, z i) - partialMarks s z L‖ ≤
      if L ≤ s.card then (2*x)^s.card else 0 := by
  have he : ∏ i ∈ s, z i = ∑ t ∈ s.powerset, ∏ i ∈ t, (z i - 1) := by
    rw [← prod_one_add]
    exact prod_congr rfl fun i _ => by ring
  let bad := s.powerset.filter fun t => ¬t.card < L
  have eq : (∏ i ∈ s, z i) - partialMarks s z L =
      ∑ t ∈ bad, ∏ i ∈ t, (z i - 1) := by
    rw [he, ← sum_filter_add_sum_filter_not s.powerset (fun t => t.card < L)]
    unfold partialMarks bad
    abel
  rw [eq]
  by_cases hm : L ≤ s.card
  · simp only [hm, ↓reduceIte]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ bad, x^s.card := by
        refine sum_le_sum fun t ht => ?_
        have hts := mem_powerset.mp (mem_filter.mp ht).1
        rw [norm_prod]
        refine le_trans (b := ∏ _i ∈ t, x) ?_ ?_
        · exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hz i (hts hi))
        · rw [prod_const]
          exact pow_le_pow_right₀ hx (card_le_card hts)
      _ ≤ ∑ _t ∈ s.powerset, x^s.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => pow_nonneg (by linarith) _)
      _ = _ := by simp [mul_pow]
  · have hem : bad = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have hl := card_le_card (mem_powerset.mp (mem_filter.mp ht).1)
      exact (mem_filter.mp ht).2 (lt_of_le_of_lt hl (lt_of_not_ge hm))
    simp [hem, hm]

/-- Control the expectation error for marked paths. See `thm:truncation`. -/
theorem truncation {Ω I : Type} [Fintype Ω] (p : Ω → ℝ) (S : Ω → Finset I)
    (z : I → ℂ) (F : Ω → ℂ) (D L : ℕ) (C x A M : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hd : 0 < D) (hc : 0 ≤ C)
    (hx : 1 ≤ x) (ha : 1 ≤ A) (hm : 0 ≤ M)
    (ht : packingTail p (fun ω => (S ω).card) D C)
    (hz : ∀ i, ‖z i - 1‖ ≤ x) (hf : ∀ ω, ‖F ω‖ ≤ M) :
    A^L * ‖∑ ω, (p ω : ℂ) * F ω *
        ((∏ i ∈ S ω, z i) - partialMarks (S ω) z L)‖ ≤
      M * ((A*(2*x))^D * Real.exp (C*(A*(2*x))^D)) := by
  have hax : 1 ≤ A*(2*x) := one_le_mul_of_one_le_of_one_le ha (by linarith)
  have ha' : 0 ≤ A := by linarith
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ha' L)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exponential p _ D C _ hp hd hc hax ht) hm)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp ω)]
  have ht' := omitted (S ω) z L x hx (fun i _ => hz i)
  by_cases h : L ≤ (S ω).card
  · simp only [h, ↓reduceIte] at ht'
    rw [mul_pow]
    calc
      _ ≤ A^(S ω).card * (p ω * M * (2*x)^(S ω).card) := by
        have := hp ω
        gcongr
        exact hf ω
      _ = _ := by ring
  · simp only [h, ↓reduceIte] at ht'
    rw [le_antisymm ht' (norm_nonneg _), mul_zero, mul_zero]
    have := hp ω
    exact mul_nonneg hm (mul_nonneg this (pow_nonneg (by linarith) _))

end CycleExpansion
