module

public import TuranTriples.Plan

@[expose] public section

namespace TuranTriples

open Finset

/-- Scale the small classes by b and allocate q = a - x + u units of Q
among c groups with either z or z+1 units each. -/
def grouped (t e b c x y a l g u j z : ℤ) : Plan :=
  let q := a - x + u
  ⟨b*x, b*y, t-b*a-c*(b*j), t+e-b*(u+2*y+2*l+2*g), b*l, b*g,
    b*j, q-z*c, b*(z+1), (z+1)*c-q, b*z⟩

theorem grouped_size (t e b c x y a l g u j z : ℤ) :
    (grouped t e b c x y a l g u j z).size = 2*t+e := by
  simp only [grouped,Plan.size,Plan.A,Plan.Q]
  ring

theorem scale_bound {t n : ℕ} (hn : 0 < n) (ht : n ≤ t) :
    let b : ℤ := (t/n : ℕ)
    1 ≤ b ∧ (n : ℤ)*b ≤ t ∧ (t : ℤ) < 2*n*b := by
  dsimp
  have h₁ : 1 ≤ t/n := (Nat.le_div_iff_mul_le hn).mpr (by simpa)
  have h₂ := Nat.div_mul_le_self t n
  have h₃ := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (t/n))
  rw [Nat.succ_mul] at h₃
  have h₄ : t < 2*n*(t/n) := by
    have hu : n ≤ t/n*n := by simpa using Nat.mul_le_mul_right n h₁
    rw [mul_assoc,mul_comm n]
    omega
  rw [mul_comm (n : ℤ)]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₄⟩

theorem groups_exist (A J l h : ℤ) (hj : 0 < J) (hl : l*J ≤ A) (hh : A < (h+1)*J) :
    ∃ c : ℤ, l ≤ c ∧ c ≤ h ∧ 0 ≤ A-c*J ∧ A-c*J < J := by
  have h₁ := Int.ediv_mul_le A (ne_of_gt hj)
  have h₂ := (Int.ediv_lt_iff_lt_mul hj).mp (show A/J < A/J+1 by omega)
  have h₃ := (Int.ediv_lt_iff_lt_mul hj).mpr hh
  rw [add_mul,one_mul] at h₂
  exact ⟨A/J, (Int.le_ediv_iff_mul_le hj).mpr hl, by omega, by omega, by omega⟩

def evenPlan (t b c : ℤ) := grouped t 0 b c 94 401 1349 865 456 1 3349 1
def shortPlan (t c : ℤ) := grouped t 1 1 c 128 535 1803 1155 609 2 4469 2
def oddPlan (t b c z : ℤ) := grouped t 1 b c 150 633 2134 1365 719 2 5283 z

theorem even_score (t b c : ℤ) :
    (evenPlan t b c).estimate t 0 =
      b^2 * (4190554*b - 4187996) + 2*b^2 * (b*3349 - (t-b*1349-c*(b*3349))) := by
  simp only [evenPlan,grouped,Plan.estimate,Plan.A,Plan.Q,cost]
  ring

theorem short_score (t c : ℤ) :
    (shortPlan t c).estimate t 1 =
      t - 2490950 + 6 * (4469 - (t-1803-c*4469)) := by
  simp only [shortPlan,grouped,Plan.estimate,Plan.A,Plan.Q,cost]
  ring

theorem odd_score₁ (t b c : ℤ) :
    (oddPlan t b c 1).estimate t 1 =
      43528808*b^3 - 20945888*b^2 - 1440*b + t*(-6*b^2+4*b-1) +
      2*b^2*(b*5283-(t-b*2134-c*(b*5283))) := by
  simp only [oddPlan,grouped,Plan.estimate,Plan.A,Plan.Q,cost]
  ring

theorem odd_score₂ (t b c : ℤ) :
    (oddPlan t b c 2).estimate t 1 =
      22515064*b^3 - 20945888*b^2 - 1440*b + t*(-2*b^2+4*b-1) +
      6*b^2*(b*5283-(t-b*2134-c*(b*5283))) := by
  simp only [oddPlan,grouped,Plan.estimate,Plan.A,Plan.Q,cost]
  ring

end TuranTriples
