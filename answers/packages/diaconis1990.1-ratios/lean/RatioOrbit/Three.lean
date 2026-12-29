module

public import RatioOrbit.Classification

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RatioOrbit



/-- Adjacent differences evolve by a linear map on a pair. See `lem:diff`. -/
theorem difference (P : Fin 3 → Fin 3 → ℝ) (f : Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, P i j = 1) :
    gaps (applyTo P f) = act (P 0 0 - P 1 0) (P 1 2 - P 0 2)
      (P 1 0 - P 2 0) (P 2 2 - P 1 2) (gaps f) := by
  simp only [Fin.sum_univ_three] at hp
  apply Prod.ext <;> simp only [gaps, act, applyTo, Fin.sum_univ_three] <;>
    linarith only [congrArg (fun z => z * f 1) (hp 0),
      congrArg (fun z => z * f 1) (hp 1), congrArg (fun z => z * f 1) (hp 2)]

/-- Detailed balance forces the diagonal ordering in the escape case. See `lem:sign`. -/
theorem reversibleOrder (P : Fin 3 → Fin 3 → ℝ) (π : Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hb : ∀ i j, π i * P i j = π j * P j i)
    (h₁ : P 1 2 - P 0 2 < 0) (h₂ : 0 < P 1 0 - P 2 0) :
    P 0 0 - P 1 0 < P 2 2 - P 1 2 := by
  simp only [Fin.sum_univ_three] at hp
  have h₃ : π 0 * π 2 * P 2 1 < π 0 * π 2 * P 0 1 := by
    calc
      _ = π 0 * π 1 * P 1 2 := by rw [mul_assoc, ← hb 1 2, ← mul_assoc]
      _ < π 0 * π 1 * P 0 2 :=
        mul_lt_mul_of_pos_left (sub_neg.mp h₁) (mul_pos (hπ _) (hπ _))
      _ = π 2 * π 1 * P 2 0 := by
        rw [mul_right_comm, hb 0 2, mul_right_comm]
      _ < π 2 * π 1 * P 1 0 :=
        mul_lt_mul_of_pos_left (sub_pos.mp h₂) (mul_pos (hπ _) (hπ _))
      _ = π 0 * π 2 * P 0 1 := by
        rw [mul_assoc, ← hb 0 1, ← mul_assoc, mul_comm (π 2) (π 0)]
  have h₄ := lt_of_mul_lt_mul_left h₃ (mul_pos (hπ 0) (hπ 2)).le
  linarith [hp 0, hp 2]

/-- A nonnegative last diagonal and strict endpoint orbit force preservation. See `thm:lazy`. -/
theorem lazy (a b c d : ℝ) (h : b < 0 → 0 < c → a < d)
    (hd : 0 ≤ d) (hs : strictAll a b c d) :
    ∀ z : ℝ × ℝ, ordered z → ordered (act a b c d z) := by
  intro z hz
  obtain ⟨ha, hc, hb, _⟩ := (strictTest _ _ _ _ h).mp hs
  exact stepOrdered ha.le hb hc.le hd hz

/-- The witness is a positive symmetric stochastic matrix. See `lem:three`. -/
theorem threeChain : symmetricChain K := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K]
  · intro i
    fin_cases i <;> norm_num [K, Fin.sum_univ_three]

/-- The endpoint has strict gaps after every positive number of steps. See `thm:three`. -/
theorem threeEndpoint :
    law (![1,0,0] : Fin 3 → ℝ) ∧
    ∀ n, interior (gaps (evolve K ![1,0,0] (n+1))) := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  have ho (k : ℕ) : gaps (evolve K ![1,0,0] k) =
      orbit (1/2) (2/5) (1/10) (-1/10) k := by
    induction k with
    | zero => norm_num [gaps, evolve, orbit]
    | succ k ih =>
      rw [evolve, difference K _ threeChain.2.2, ih, orbit]
      norm_num [K]
  intro n
  rw [ho]
  apply (strictTest _ _ _ _ (by norm_num)).mpr
  norm_num

/-- A decreasing probability law gains a negative gap. See `lem:failure`. -/
theorem threeFailure :
    let p : Fin 3 → ℝ := ![1/2,1/2,0]
    law p ∧ ordered (gaps p) ∧ (gaps (applyTo K p)).2 = -1/20 := by
  intro p
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_three]
  · norm_num [p, ordered, gaps]
  · norm_num [p, gaps, applyTo, K, Fin.sum_univ_three]

end RatioOrbit
