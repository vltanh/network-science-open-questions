module

public import LateClique.Score

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

lemma red_power {A N : ℝ} (hA : 0 ≤ A) (hN : 0 < N) (hρ : 0 ≤ ρ)
    (h : N ≤ ρ*A) (hz : 0 < z) (hu : z ≤ 1) (k : ℕ) :
    A*z^k + k * (z^k * ((1-z)/z)) ≤ A*(z+(ρ/N)*(1-z))^k := by
  have hb := one_add_mul_le_pow (a:=(ρ/N)*((1-z)/z)) (by
    have h₁ : 0 ≤ 1-z := sub_nonneg.mpr hu
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) k
  calc
    _ ≤ A*z^k * (1 + k*((ρ/N)*((1-z)/z))) := by
      rw [mul_add,mul_one]
      apply add_le_add_right
      have hm : 1 ≤ A*(ρ/N) := by rw [← mul_div_assoc,le_div_iff₀ hN,mul_comm A,one_mul]; exact h
      have h₁ : 0 ≤ 1-z := sub_nonneg.mpr hu
      convert mul_le_mul_of_nonneg_right hm (show 0 ≤ (k:ℝ) * (z^k*((1-z)/z)) by
        positivity) using 1 <;> ring
    _ ≤ A*z^k * (1 + (ρ/N)*((1-z)/z))^k :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [mul_assoc,← mul_pow]
      congr 2
      field_simp

lemma blue_power {A N : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N) (h : A ≤ N)
    (hz : 0 ≤ z) (k : ℕ) :
    A*z^k - k * z^k ≤ A*(z*(1-1/N))^k := by
  have hN' : 0 < N := by linarith
  have hu : 1/N ≤ 1 := by rw [div_le_iff₀ hN',one_mul]; exact hN
  have hb := one_add_mul_le_pow (a:=-(1/N)) (by linarith) k
  rw [← sub_eq_add_neg] at hb
  rw [mul_pow,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (show 0 ≤ A*z^k by positivity))
  have hm : A*(1/N) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_iff₀ hN',one_mul]; exact h
  nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (k:ℝ)*z^k by positivity)]

lemma early_power {A T G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hz : 0 < z) (hu : z ≤ 1)
    (h : 4*T ≤ A*z) :
    A*(G*z) + T*(G*(1/z-z)) ≤ A*((1+z)/2*G) := by
  have h₁ : 0 ≤ 1/z-z := by
    rw [sub_nonneg,le_div_iff₀ hz]
    nlinarith
  have h₃ : A*z*(1/z-z) ≤ 2*A*(1-z) := by
    have he : A*z*(1/z-z) = A*(1-z*z) := by field_simp
    rw [he]
    nlinarith [mul_nonneg hA (sq_nonneg (1-z))]
  nlinarith only [mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h h₁).trans h₃) hG]

end LateClique
