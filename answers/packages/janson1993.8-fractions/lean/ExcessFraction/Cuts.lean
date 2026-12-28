module

public import ExcessFraction.Quotient

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcessFraction


/-- Every deeper truncation has the same coefficient in degree n. See `thm:stable`. -/
theorem stable {X : Type} (K : (X → ℝ) → X → ℝ) (d n : ℕ) (hd : n ≤ d) :
    cut K d n = cut K n n := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    funext x
    cases d with
    | zero =>
      obtain rfl : n = 0 := by omega
      rfl
    | succ d =>
      cases n with
      | zero => simp [cut, reciprocal]
      | succ n =>
        rw [cut, reciprocal, cut, reciprocal]
        apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        rw [ih i h d (by omega), ih i h n (by omega)]
        rw [← cut.eq_2, ← cut.eq_2]
        rw [ih (n-i) (by omega) (d+1) (by omega),
          ih (n-i) (by omega) (n+1) (by omega)]

/-- The stabilized coefficients satisfy the full reciprocal recurrence. See `thm:expansion`. -/
theorem expansion {X : Type} (K : (X → ℝ) → X → ℝ) (n : ℕ) (x : X) :
    cut K (n+1) (n+1) x =
      ∑ i ∈ range (n+1), K (cut K i i) x * cut K (n-i) (n-i) x := by
  conv_lhs => rw [cut, reciprocal]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [stable K n i (by omega), ← cut.eq_2, stable K (n+1) (n-i) (by omega)]

private theorem posCut {X : Type} (K : (X → ℝ) → X → ℝ) (valid : X → Prop)
    (pos : ∀ f : X → ℝ, (∀ x, valid x → 0 ≤ f x) → ∀ x, valid x → 0 ≤ K f x)
    (d n : ℕ) (x : X) (hx : valid x) : 0 ≤ cut K d n x := by
  induction d generalizing n x with
  | zero => simp only [cut]; split <;> norm_num
  | succ d ih =>
    induction n using Nat.strong_induction_on with
    | ind n h =>
      cases n with
      | zero => simp [cut, reciprocal]
      | succ n =>
        rw [cut, reciprocal]
        apply sum_nonneg
        intro i _
        rw [← cut.eq_2]
        exact mul_nonneg (pos _ (ih i) x hx) (h (n-i) (by omega))

/-- The integral transition preserves nonnegativity on the quadrant. See `thm:branch`. -/
theorem branchNonneg (q : ℝ) (hq : 0 ≤ q) (d n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ cut (branch q) d n (a,b) := by
  apply posCut (branch q) (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) _ d n (a,b) ⟨ha,hb⟩
  intro f hf p hp
  apply intervalIntegral.integral_nonneg hp.1
  intro u hu
  exact hf _ ⟨add_nonneg hp.2 (mul_nonneg hq hu.1), mul_nonneg hq (sub_nonneg.mpr hu.2)⟩

/-- Nonnegative scalar weights give nonnegative formal convergents. See `thm:scalar`. -/
theorem scalarNonneg (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (d n i : ℕ) :
    0 ≤ cut (scalar a) d n i := by
  apply posCut (scalar a) (fun _ => True) _ d n i trivial
  intro f hf j _
  exact mul_nonneg (ha _) (hf _ trivial)

end ExcessFraction
