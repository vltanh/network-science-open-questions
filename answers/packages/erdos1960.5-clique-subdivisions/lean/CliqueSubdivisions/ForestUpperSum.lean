module

public import CliqueSubdivisions.ForestUpperPoint

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Forest

open Real

variable {n : ℕ} {z : ℝ}

private lemma upper_geom (hn : 0 < n) (hz : Small z) (k : ℕ) :
    (∑ m ∈ range k, 2*(2415919104*exp 3) / √(n*z) * exp (-(m:ℝ)/(12800/z))) ≤
      51200*(2415919104*exp 3) / √(n*z^3) := by
  have hz₀ := hz.pos
  have hd : 1 ≤ 12800/z := (le_div_iff₀ hz₀).mpr (by linarith only [hz.small])
  have he : √(n*z^3) = √(n*z)*z := by
    rw [show (n:ℝ)*z^3 = n*z*z^2 by ring, sqrt_mul (by positivity), sqrt_sq hz₀.le]
  rw [← mul_sum, he]
  refine (mul_le_mul_of_nonneg_left (exp_tail hd k) (by positivity)).trans_eq ?_
  field_simp
  ring

private lemma exp_six {x : ℝ} (hx : 0 < x) : exp (-x) ≤ (Nat.factorial 6:ℝ) / x^6 := by
  rw [exp_neg, ← inv_div]
  exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (pow_div_factorial_le_exp _ hx.le 6)

private lemma upper_crude (hn : 0 < n) (hz : Small z) (hg : 64 ≤ n*z^3) :
    (∑ _m ∈ range (n.choose 2+1), 18*exp 3*√n * exp (-(n*z/5120000))) ≤
      36*exp 3 * (Nat.factorial 6:ℝ) * 5120000^6 / n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz₀ := hz.pos
  have hs : √(n:ℝ) ≤ n := (sqrt_le_left hp.le).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hn' hp.le])
  have hc : (n.choose 2:ℝ)+1 ≤ 2*(n:ℝ)^2 := by
    have hc' : (n.choose 2:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
    linarith only [hc',one_le_pow₀ hn' (n:=2)]
  have h₄ : (n:ℝ)^4 ≤ (n*z)^6 := by
    have h₁ : 1 ≤ (n:ℝ)*z^3 := by linarith only [hg]
    calc
      _ ≤ (n:ℝ)^4 * (n*z^3)^2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)
      _ = _ := by ring
  have he : exp (-(n*z/5120000)) ≤ (Nat.factorial 6:ℝ)*5120000^6 / (n:ℝ)^4 := by
    refine (exp_six (by positivity)).trans ?_
    rw [div_pow, div_div_eq_mul_div]
    gcongr
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 2*(n:ℝ)^2 * (18*exp 3*n * ((Nat.factorial 6:ℝ)*5120000^6 / (n:ℝ)^4)) := by gcongr
    _ = _ := by field_simp; ring

/-- The upper remote strips have total mass bounded by a constant times 1/√(nz³) + 1/n. -/
lemma high_remote_le (hn : 0 < n) (hz : Small z) (hg : 64 ≤ n*z^3) :
    (∑ m ∈ range (n.choose 2+1),
      if 49*z/100 ≤ radius (parameter z/n) m ∧ ¬ Central z (radius (parameter z/n) m)
        then strip n m (parameter z/n) 0 else 0) ≤
    51200*(2415919104*exp 3) / √(n*z^3) + 36*exp 3 * (Nat.factorial 6:ℝ) * 5120000^6 / n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw := div_pos (parameter_pos hz.pos) hn'
  have hc : parameter z = n*(parameter z/n) := (mul_div_cancel₀ _ hn'.ne').symm
  refine le_trans ?_ (add_le_add (upper_geom hn hz (n.choose 2+1)) (upper_crude hn hz hg))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m _
  split
  · rename_i h
    exact upper_strip hz hn hw hc hg h.1 h.2
  · positivity

end CliqueSubdivisions.Forest
