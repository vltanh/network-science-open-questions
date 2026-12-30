module

public import CutPrice.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutPrice


variable {E : Type} [DecidableEq E]

/-- The rounded row for independent path supports and a binary side indicator. See `thm:paths`. -/
theorem paths {P E : Type} [DecidableEq E] (p : Finset P) (arcs : P → Finset E)
    (c : P → ℕ) (r β γ : E → ℕ) (R a : ℕ) (x : ℚ) (hx : 0 ≤ x)
    (indep : (p : Set P).PairwiseDisjoint arcs)
    (cheap : ∀ i ∈ p, ∀ e ∈ arcs i, c i ≤ r e)
    (cross : ∀ i ∈ p, ∃ e ∈ arcs i, 1 ≤ a + β e + γ e)
    (budget : (∑ e ∈ p.biUnion arcs, r e * γ e) ≤ R) :
    let b := ⌈score c R x p⌉₊
    b ≤ b * a + ∑ e ∈ p.biUnion arcs, β e := by
  dsimp only
  by_cases hz : a = 0
  · rw [hz,mul_zero,zero_add,Nat.ceil_le]
    have one : ∀ i ∈ p, cap c x i ≤ ∑ e ∈ arcs i, ((β e : ℚ) + x * (r e * γ e)) := by
      intro i hi
      obtain ⟨e,he,h⟩ := cross i hi
      apply le_trans _ (single_le_sum (f := fun j => (β j : ℚ) + x * (r j * γ j))
        (fun _ _ => by positivity) he)
      by_cases bg : 1 ≤ β e
      · have b : (1:ℚ) ≤ β e := by exact_mod_cast bg
        exact (min_le_left _ _).trans (b.trans (le_add_of_nonneg_right (by positivity)))
      · have g : 1 ≤ γ e := by omega
        have f := (cheap i hi e he).trans (Nat.le_mul_of_pos_right (r e) g)
        apply (min_le_right _ _).trans
        exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast f) hx)
    have su := sum_le_sum one
    rw [← sum_biUnion indep, sum_add_distrib, ← mul_sum] at su
    unfold score
    have bg : (∑ e ∈ p.biUnion arcs, (r e : ℚ) * γ e) ≤ R := by exact_mod_cast budget
    rw [Nat.cast_sum]
    linarith [mul_le_mul_of_nonneg_left bg hx]
  · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans (Nat.le_add_right _ _)

/-- The upper bound when every path row receives the same weight. See `prop:uniform`. -/
theorem uniform (k d R : ℕ) (hd : 0 < d) (a x : ℚ)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hv : a ≤ x * d) :
    k * a - x * R ≤ max 0 ((k : ℚ) - threshold d * R) := by
  have dp : (0:ℚ) < d := by exact_mod_cast hd
  have lower : a * threshold d ≤ x := by
    unfold threshold
    rw [← mul_div_assoc,mul_one,div_le_iff₀ dp]
    exact hv
  calc
    _ ≤ a * ((k : ℚ) - threshold d * R) := by
      linarith [mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α := ℚ) R)]
    _ ≤ a * max 0 ((k : ℚ) - threshold d * R) := mul_le_mul_of_nonneg_left (le_max_right _ _) ha
    _ ≤ _ := mul_le_of_le_one_left (le_max_left _ _) hu

end CutPrice
