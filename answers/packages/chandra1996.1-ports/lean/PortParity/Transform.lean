module

public import PortParity.Obstruction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PortParity



/-- Binary characters multiply under addition. See `lem:xor`. -/
theorem xor (x y : Bit) : char (x+y) = char x * char y := by
  by_cases hx : x = 0
  · simp [hx, char]
  by_cases hy : y = 0
  · simp [hy, char]
  have both : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a+b = 0 := by decide
  simp [char, hx, hy, both x y hx hy]

/-- Summing all sign characters detects the zero vector. See `lem:ortho`. -/
theorem orthogonal {E : Type} [Fintype E] (x : E → Bit) :
    (∑ y : E → Bit, char (dot x y)) =
      if x = 0 then (Fintype.card (E → Bit) : ℚ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, dot, char]
  simp only [hx, ↓reduceIte]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let e : E → Bit := Pi.single i 1
  have he (y : E → Bit) : dot x (y + e) = dot x y + x i := by
    simp [dot, Pi.add_apply, mul_add, sum_add_distrib, e, Pi.single_apply]
  have h := Equiv.sum_comp (Equiv.addRight e) (fun y => char (dot x y))
  change (∑ y, char (dot x (y + e))) = ∑ y, char (dot x y) at h
  have neg : char (x i) = -1 := by simp [char, hi]
  simp_rw [he, PortParity.xor, neg, mul_neg_one, sum_neg_distrib] at h
  linarith

/-- The character of a row sum is the product of the row characters. See `lem:product`. -/
theorem signProduct {E : Type} [Fintype E] (X : ℕ → E → Bit)
    (s : Finset ℕ) (y : E → Bit) :
    char (dot (∑ i ∈ s, X i) y) = ∏ i ∈ s, char (dot (X i) y) := by
  induction s using Finset.induction_on with
  | empty => simp [dot, char]
  | @insert i s hi ih =>
    have hd (x z : E → Bit) : dot (x+z) y = dot x y + dot z y := by
      simp [dot, add_mul, sum_add_distrib]
    rw [sum_insert hi, hd, PortParity.xor, ih, prod_insert hi]

/-- Product averaging counts a vanishing relation. See `thm:transform`. -/
theorem transform {E : Type} [Fintype E] (X : ℕ → E → Bit)
    (s : Finset ℕ) :
    (∑ y : E → Bit, ∏ i ∈ s, char (dot (X i) y)) =
      if ∑ i ∈ s, X i = 0 then (Fintype.card (E → Bit) : ℚ) else 0 := by
  simp_rw [← signProduct]
  exact orthogonal _

/-- The sum over nonempty subsets has the binomial form. See `lem:subset`. -/
theorem subsetSum (h : ℚ) (s : Finset ℕ) :
    (∑ u ∈ s.powerset.erase ∅, h^u.card) = (1+h)^s.card - 1 := by
  have h0 : (∅ : Finset ℕ) ∈ s.powerset := by simp
  have hp := Finset.prod_one_add (f := fun _ : ℕ => h) s
  simp only [prod_const] at hp
  rw [hp, ← sum_erase_add _ _ h0]
  simp

/-- A linear estimate in the small moment range. See `lem:small`. -/
theorem smallMoment (h : ℚ) (n : ℕ) (hh : 0 ≤ h) (hn : n*h ≤ 1/2) :
    (1+h)^n - 1 ≤ 2*n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hn' : n*h ≤ 1/2 := by linarith
    have hp := mul_le_mul_of_nonneg_right (ih hn') (show 0 ≤ 1+h by positivity)
    rw [pow_succ, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right hn' hh]

/-- Small geometric multipliers control all nonempty choices of intervals. See `lem:moment`. -/
theorem momentBound (h : ℚ) (s : Finset ℕ)
    (hh : 0 ≤ h) (hs : s.card*h ≤ 1/2) :
    (∑ u ∈ s.powerset.erase ∅, h^u.card) ≤ 2*s.card*h := by
  rw [subsetSum]
  exact smallMoment h s.card hh hs

/-- Dependencies supported on at least two intervals have a quadratic weight bound. See `lem:quad`. -/
theorem quadratic (h : ℚ) (n : ℕ)
    (hh : 0 ≤ h) (hn : n*h ≤ 1/2) :
    (1+h)^n - 1 - n*h ≤ 2*(n*h)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hn' : n*h ≤ 1/2 := by linarith
    specialize ih hn'
    have hp := mul_le_mul_of_nonneg_right (smallMoment h n hh hn') hh
    rw [pow_succ, Nat.cast_succ]
    linarith [sq_nonneg h, show 0 ≤ (n : ℚ)*h^2 by positivity]

end PortParity
