module

public import RatioOrbit.Three

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RatioOrbit



/-- The family is positive, symmetric, stochastic and strictly lazy. See `lem:four`. -/
theorem fourChain (t : ℝ) (ht : 0 < t) (ht' : t < 1/72) :
    symmetricChain (L t) ∧ ∀ i, 1/2 < L t i i := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L, v, w] <;> linarith
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp only [L, ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  · intro i
    fin_cases i <;> norm_num [L, v, w, Fin.sum_univ_four] <;> ring
  · intro i
    fin_cases i <;> norm_num [L, v, w] <;> linarith

/-- The two contrasts evolve by scalar factors. See `lem:moments`. -/
theorem moments (t : ℝ) (q : Fin 4 → ℝ) :
    V (applyTo (L t) q) = (1/2 + 20*t)*V q ∧
    W (applyTo (L t) q) = (1/2 + 18*t)*W q := by
  constructor <;> norm_num [V, W, applyTo, L, v, w, Fin.sum_univ_four] <;> ring

/-- The contrast cone is invariant and yields strict inequalities. See `lem:step`. -/
theorem coneStep (t : ℝ) (q : Fin 4 → ℝ) (ht : 0 < t) (hq : sortedFour q)
    (hc : cone q) : strictFour (applyTo (L t) q) ∧ cone (applyTo (L t) q) := by
  have h₁ : 0 < V q := by unfold cone at hc; linarith [abs_nonneg (W q)]
  constructor
  · have h₂ : 9 * W q < 2 * V q :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) hc
    have h₃ : 9 * (-W q) < 2 * V q :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)) hc
    have h₄ := mul_lt_mul_of_pos_left h₂ ht
    have h₅ := mul_lt_mul_of_pos_left h₃ ht
    rcases hq with ⟨ha, hb, hd⟩
    unfold V W at h₄ h₅
    unfold strictFour
    norm_num [applyTo, Fin.sum_univ_four, L, v, w]
    exact ⟨by linarith, by linarith, by linarith⟩
  · unfold cone at hc ⊢
    rw [(moments t q).1, (moments t q).2, abs_mul,
      abs_of_pos (show 0 < 1/2 + 18*t by positivity)]
    have h := mul_lt_mul_of_pos_left hc (show 0 < 1/2 + 18*t by positivity)
    linarith [mul_pos ht h₁]

/-- All ordered vectors in the cone have strict positive-time orbits. See `thm:orbit`. -/
theorem coneOrbit (t : ℝ) (q : Fin 4 → ℝ) (ht : 0 < t) (hq : sortedFour q)
    (hc : cone q) : ∀ n, strictFour (evolve (L t) q (n+1)) := by
  intro n
  suffices h : strictFour (evolve (L t) q (n+1)) ∧ cone (evolve (L t) q (n+1)) from h.1
  induction n with
  | zero => exact coneStep _ _ ht hq hc
  | succ n ih =>
    exact coneStep _ _ ht ⟨ih.1.1.le, ih.1.2.1.le, ih.1.2.2.le⟩ ih.2

/-- The point mass at zero belongs to the strict orbit family. See `thm:endpoint`. -/
theorem fourEndpoint (t : ℝ) (ht : 0 < t) :
    law (![1,0,0,0] : Fin 4 → ℝ) ∧
    ∀ n, strictFour (evolve (L t) ![1,0,0,0] (n+1)) := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_four]
  apply coneOrbit t _ ht
  · norm_num [sortedFour]
  · norm_num [cone, V, W]

/-- An initial segment law loses the last inequality. See `lem:fourloss`. -/
theorem fourFailure (t : ℝ) :
    let p : Fin 4 → ℝ := ![1/2,1/2,0,0]
    law p ∧ sortedFour p ∧ applyTo (L t) p 2 - applyTo (L t) p 3 = -t/2 := by
  intro p
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_four]
  · norm_num [p, sortedFour]
  · norm_num [p, applyTo, L, v, w, Fin.sum_univ_four]
    ring

end RatioOrbit
