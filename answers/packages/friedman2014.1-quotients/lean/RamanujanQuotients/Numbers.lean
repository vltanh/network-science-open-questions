module

public import RamanujanQuotients.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RamanujanQuotients

/-- A nonscalar two by two matrix squares to a scalar exactly at trace zero. See `lem:trace`. -/
theorem traceZero {K : Type} [Field K] (a b c d : K)
    (hn : ¬ (a = d ∧ b = 0 ∧ c = 0)) :
    (a^2 + b*c = c*b + d^2 ∧ a*b + b*d = 0 ∧ c*a + d*c = 0) ↔ a+d = 0 := by
  constructor
  · rintro ⟨h,g,f⟩
    by_contra e
    apply hn
    refine ⟨sub_eq_zero.mp ?_, ?_, ?_⟩
    · apply (mul_eq_zero.mp (show (a-d)*(a+d) = 0 by
        linear_combination h)).resolve_right e
    · apply (mul_eq_zero.mp (show (a+d)*b = 0 by
        linear_combination g)).resolve_left e
    · apply (mul_eq_zero.mp (show c*(a+d) = 0 by
        linear_combination f)).resolve_right e
  · intro h
    rw [show d = -a by linear_combination h]
    constructor
    · ring
    constructor <;> ring

/-- A choice of scalar coefficient avoids the forbidden residues. See `lem:candidate`. -/
theorem candidate (P Q : ℕ) (hp : P % 4 = 1) (hq : Q % 8 = 1)
    (hl : 9*Q < P) :
    ∃ r m : ℕ, (r = 1 ∨ r = 3) ∧ 0 < m ∧ P = r^2 * Q + 4*m ∧ suitable m := by
  by_cases h : suitable ((P-Q)/4)
  · refine ⟨1, (P-Q)/4, Or.inl rfl, ?_, ?_, h⟩ <;> norm_num <;> omega
  · refine ⟨3, (P-9*Q)/4, Or.inr rfl, ?_, ?_, ?_⟩
    · omega
    · norm_num; omega
    · unfold suitable at *
      omega

/-- The selected residues avoid every three-square obstruction. See `lem:admissible`. -/
theorem admissible (m : ℕ) (hm : suitable m) :
    ∀ a b : ℕ, m ≠ 4^a * (8*b+7) := by
  intro a b
  unfold suitable at hm
  cases a with
  | zero => simp only [pow_zero, one_mul]; omega
  | succ a =>
    rw [pow_succ, mul_comm (4^a), mul_assoc]
    omega

/-- The three-square theorem gives a primitive norm representative. See `thm:witness`. -/
theorem witness (P q p : ℕ) (hp : P % 4 = 1) (hq : q^2 % 8 = 1)
    (hl : 9*q^2 < P) (hprime : Nat.Prime p) (hlarge : 5 ≤ p) (hne : ¬p ∣ q)
    (hleg : ∀ m : ℕ, 0 < m → (∀ a b : ℕ, m ≠ 4^a * (8*b+7)) →
      ∃ x y z : ℕ, m = x^2 + y^2 + z^2) :
    ∃ r x y z : ℕ, (r = 1 ∨ r = 3) ∧ ¬p ∣ r*q ∧
      P = (r*q)^2 + (2*x)^2 + (2*y)^2 + (2*z)^2 := by
  obtain ⟨r,m,hr,hm,e,h⟩ := candidate P (q^2) hp hq hl
  obtain ⟨x,y,z,hu⟩ := hleg m hm (admissible m h)
  refine ⟨r,x,y,z,hr,?_,?_⟩
  · intro hd
    have hpr := (hprime.dvd_mul.mp hd).resolve_right hne
    have hpos : 0 < r := by omega
    have := Nat.le_of_dvd hpos hpr
    omega
  · rw [e, hu]
    ring

end RamanujanQuotients
