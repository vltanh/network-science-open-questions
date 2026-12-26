module

public import Permeability.Defs
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

public section

open Finset
namespace Permeability

variable {E : Type*} [DecidableEq E] {q : ℝ}

/-- The common bonds are counted twice by the product of the marginals. -/
theorem dry_product (q : ℝ) (A B : Finset E) :
    dry q A * dry q B = dry q (A ∪ B) * q ^ (A ∩ B).card := by
  unfold dry
  rw [← pow_add, ← pow_add, card_union_add_card_inter]

theorem identify {E' : Type*} [DecidableEq E'] (h0 : 0 < q) (h1 : q < 1)
    (A B : Finset E) (C D : Finset E')
    (a : dry q A = dry q C) (b : dry q B = dry q D)
    (c : dry q (A ∪ B) = dry q (C ∪ D)) :
    (A ∩ B).card = (C ∩ D).card := by
  have f := dry_product q A B
  rw [a, b, c, dry_product] at f
  have nz : dry q (C ∪ D) ≠ 0 := (pow_pos h0 _).ne'
  exact (pow_right_strictAnti₀ h0 h1).injective (mul_left_cancel₀ nz f.symm)

theorem joint_lower {D m : ℕ} (hD : 0 < D) (hm : m ≤ 2*D)
    (hq : q = 1 - 1/(2*(D : ℝ))) :
    1/4 ≤ q^m := by
  have d : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hp : 0 < 1/(2*(D : ℝ)) := by positivity
  have hp' : 1/(2*(D : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*(D : ℝ))]
    linarith
  have a := one_add_mul_le_pow (show -2 ≤ -(1/(2*(D : ℝ))) by linarith) D
  have b : 1/2 ≤ q^D := by
    rw [hq, sub_eq_add_neg]
    refine le_trans ?_ a
    have : (D : ℝ) ≠ 0 := by linarith
    apply le_of_eq
    field_simp
    ring
  refine le_trans ?_ (pow_le_pow_of_le_one (by linarith : 0 ≤ q) (by linarith) hm)
  rw [mul_comm, pow_mul]
  nlinarith

/-- For incident sets in a simple graph, the covariance of the dry
indicators separates edges and nonedges. -/
theorem covariance {D : ℕ} (hD : 0 < D) (hq : q = 1 - 1/(2*(D : ℝ)))
    (A B : Finset E) (ha : A.card ≤ D) (hb : B.card ≤ D)
    (simple : (A ∩ B).card ≤ 1) :
    ((A ∩ B).card = 0 ∧ dry q (A ∪ B) - dry q A * dry q B = 0) ∨
    ((A ∩ B).card = 1 ∧ 1/(8*(D : ℝ)) ≤ dry q (A ∪ B) - dry q A * dry q B) := by
  rw [dry_product]
  by_cases h : (A ∩ B).card = 0
  · left
    simp [h]
  have e : (A ∩ B).card = 1 := by omega
  refine .inr ⟨e, ?_⟩
  rw [e, pow_one, ← mul_one_sub, hq, sub_sub_cancel]
  have hu : (A ∪ B).card ≤ 2*D := by have := card_union_add_card_inter A B; omega
  have bound := joint_lower hD hu (q := 1-1/(2*(D : ℝ))) rfl
  unfold dry
  convert mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 1/(2*(D : ℝ))) using 1
  ring

/-- Uniform estimation errors in the marginal and joint probabilities
give a threshold test with a strict gap. -/
theorem threshold {a b c a' b' c' e : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b') (hb1 : b' ≤ 1)
    (he : 0 < e) (ea : |a'-a| ≤ e) (eb : |b'-b| ≤ e) (ec : |c'-c| ≤ e) :
    (c - a*b = 0 → c'-a'*b' < 4*e) ∧ (8*e ≤ c-a*b → 4*e < c'-a'*b') := by
  have f : |(a'-a)*b'| ≤ e := by
    rw [abs_mul, abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_right ea hb).trans (mul_le_of_le_one_right he.le hb1)
  have g : |(b'-b)*a| ≤ e := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_right eb ha).trans (mul_le_of_le_one_right he.le ha1)
  rcases abs_le.mp f with ⟨f0, f1⟩
  rcases abs_le.mp g with ⟨g0, g1⟩
  rcases abs_le.mp ec with ⟨c0, c1⟩
  constructor <;> intro h <;> linarith

end Permeability
