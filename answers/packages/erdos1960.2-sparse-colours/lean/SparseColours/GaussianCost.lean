module

public import SparseColours.Centre

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ : ℝ}
open Real (sqrt exp)

open Filter Topology

def tube (Γ : ℕ) (D : ℝ) := spread Γ D + lip Γ*D + lip Γ + D + 1

lemma spread_pos (Γ : ℕ) {D : ℝ} (hD : 0 < D) : 0 < spread Γ D :=
  add_pos (start_pos _) (mul_pos (lip_pos _) hD)

lemma tube_pos (Γ : ℕ) {D : ℝ} (hD : 0 < D) : 0 < tube Γ D := by
  have := lip_pos Γ
  have := spread_pos Γ hD
  unfold tube
  positivity

lemma tube_bound {z k t n D : ℝ} (hD : 0 < D) (hz : 0 ≤ z)
    (hk : k ≤ z+D*sqrt n) (ht : t ≤ spread Γ D * sqrt n) :
    k ≤ tube Γ D * (sqrt n + z) ∧ t + lip Γ*k ≤ tube Γ D * (sqrt n + z) := by
  have he := lip_pos Γ
  have hp := spread_pos Γ hD
  have h₁ : z + D * sqrt n ≤ tube Γ D * (sqrt n + z) := by
    rw [mul_add,add_comm z]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (le_mul_of_one_le_left hz ?_)
    · unfold tube
      linarith [mul_pos he hD]
    unfold tube
    linarith [mul_pos he hD]
  have h₂ : spread Γ D * sqrt n + lip Γ * (z + D * sqrt n) ≤ tube Γ D * (sqrt n + z) := by
    rw [mul_add (lip Γ),mul_add (tube Γ D)]
    have h₀ : spread Γ D + lip Γ*D ≤ tube Γ D := by unfold tube; linarith
    have h' : lip Γ ≤ tube Γ D := by unfold tube; linarith [mul_pos he hD]
    linarith only [mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg n),mul_le_mul_of_nonneg_right h' hz]
  exact ⟨hk.trans h₁,(add_le_add ht (mul_le_mul_of_nonneg_left hk he.le)).trans h₂⟩

def radius (b A : ℝ) := min (1/2) (b/(4*A))

def exponent (b A : ℝ) := 8*A^2/b

lemma radius_pos {b A : ℝ} (hb : 0 < b) (ha : 0 < A) : 0 < radius b A := by
  unfold radius
  positivity

lemma tube_small {b A z n : ℝ} (ha : 0 < A) (hn : 0 < n)
    (hz : z ≤ radius b A*n) (hs : sqrt n ≤ radius b A*n) :
    2*(A*(sqrt n+z)) ≤ b*n := by
  have hh : 4*A*radius b A ≤ b := by
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 4*A)]
    exact min_le_right _ _
  have hl := mul_le_mul_of_nonneg_left (add_le_add hs hz) ha.le
  linarith only [hl,mul_le_mul_of_nonneg_right hh hn.le]

lemma travel_exponent {n z k b β A : ℝ} (hn : 0 < n) (hb : 0 < b) (ha : 0 < A)
    (hz : 0 ≤ z) (hβ : b*n ≤ β) (hk : k ≤ A*(sqrt n+z)) :
    k*(4*(A*(sqrt n+z))/β) ≤ exponent b A + exponent b A * z^2 / n := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  let T := A*(sqrt n+z)
  have hT : 0 < T := by unfold T; positivity
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 4*T/β)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*T) (by positivity) hβ) hT.le).trans ?_
  have he : (sqrt n+z)^2 ≤ 2*n+2*z^2 := by
    linarith only [sq_nonneg (sqrt n-z),Real.sq_sqrt hn.le]
  unfold T exponent
  field_simp
  nlinarith only [he]

end SparseColours.Occ
