module

public import ColorForest.Reports

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ColorForest



/-- The logarithmic derivative of the scaled path factor is negative. See `lem:tail`. -/
theorem tailStep (c u : ℝ) (hc : 291/100 ≤ c)
    (hu : 0 ≤ u) (hv : u ≤ 9/100) :
    (2-u)*(3+c) + (2-u)*c/2000 < 2*(8285/10000)*(1-u)*c*(3+c) := by
  have h : 0 ≤ c := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hv (show 0 ≤ c*(3+c) by positivity)
  have h₂ := mul_nonneg hu (show 0 ≤ 3+c by positivity)
  have h₃ := mul_nonneg hu h
  nlinarith

/-- The path factor starts strictly below one. See `lem:base`. -/
theorem pathProduct (x : ℝ) (h : x ≥ 82858/100000) :
    2*(291/100)*(1-x) ≤ 998/1000 := by
  linarith

/-- A decay factor pays for the path count. See `lem:charge`. -/
theorem charge (k N : ℕ) (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 < r) (h : p*q*r ≤ 1) :
    (N:ℝ)*p^k*q^k ≤ N/r^k := by
  apply (le_div_iff₀ (by positivity : 0 < r^k)).mpr
  have h₁ := pow_le_pow_left₀ (show 0 ≤ p*q*r by positivity) h k
  rw [one_pow, mul_pow, mul_pow] at h₁
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (N : ℝ) by positivity)]

/-- A marked vertex on every path excludes any residual path in the family. See `lem:residual`. -/
theorem residual {V : Type} (P : Finset (Finset V)) (A : Finset V)
    (h : ∀ p ∈ P, ∃ v ∈ p, v ∈ A) :
    ∀ p ∈ P, ¬ Disjoint p A := by
  intro p hp hd
  obtain ⟨v, hv, ha⟩ := h p hp
  exact Finset.disjoint_left.mp hd hv ha

/-- Assignments on child regions that agree on the boundary form a coloring. See `thm:combine`. -/
theorem combine {V J C : Type} (fixed : V → Prop) [DecidablePred fixed]
    (child : V → J) (a : V → C) (choice : J → V → C) (E : V → V → Prop)
    (hsep : ∀ u v, E u v → ¬ fixed u → ¬ fixed v → child u = child v)
    (ha : ∀ u v, E u v → fixed u → fixed v → a u ≠ a v)
    (hh : ∀ j u, fixed u → choice j u = a u)
    (hc : ∀ j u v, E u v → (fixed u ∨ child u = j) →
      (fixed v ∨ child v = j) → choice j u ≠ choice j v) :
    ∀ u v, E u v → joined fixed child a choice u ≠ joined fixed child a choice v := by
  intro u v e
  by_cases hu : fixed u
  · by_cases hv : fixed v
    · simpa [joined, hu, hv] using ha u v e hu hv
    · have h := hc (child v) u v e (.inl hu) (.inr rfl)
      rw [hh (child v) u hu] at h
      simpa [joined, hu, hv] using h
  · by_cases hv : fixed v
    · have h := hc (child u) u v e (.inr rfl) (.inl hv)
      rw [hh (child u) v hv] at h
      simpa [joined, hu, hv] using h
    · have h := hc (child v) u v e (.inr (hsep u v e hu hv)) (.inr rfl)
      simpa [joined, hu, hv, hsep u v e hu hv] using h

end ColorForest
