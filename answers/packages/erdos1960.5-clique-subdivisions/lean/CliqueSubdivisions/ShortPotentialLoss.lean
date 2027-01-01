module

public import CliqueSubdivisions.ShortPotentialBase

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {Q : ℝ} {k h : ℕ}

lemma weight_mul_mono : Monotone (fun j : ℕ => (j:ℝ)*weight j) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · norm_num [weight]
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [weight_step hj,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith only [mul_nonneg (weight_nonneg j) (sub_nonneg.mpr h)]

private lemma collision_factor {a t k h : ℝ} (ha : 0 < a) (hk : a ≤ k)
    (hu : k ≤ 3*a) (hl : k-a ≤ 2) (hh : 0 ≤ h) (hh' : h ≤ k)
    (ht : 0 ≤ t) (ht' : t ≤ 1/32) :
    k/a * (1+t*h/a) ≤ 1+t*h/k+16/k := by
  have hv := ha.trans_le hk
  have hi : t*h ≤ a := by
    linarith only [mul_le_mul_of_nonneg_right ht' hh,hh',hu,ha]
  have hb : k*a + t*h*(k+a) ≤ 7*a^2 := by
    have hw := mul_le_mul hi (show k+a ≤ 4*a by linarith only [hu])
      (by positivity) ha.le
    linarith only [hw,mul_le_mul_of_nonneg_right hu ha.le]
  have he := mul_le_mul hl hb (by positivity) (by norm_num)
  field_simp
  linarith only [he,sq_nonneg a]

theorem collision_le {k' h' : ℕ} (hq : 1 ≤ Q) (hq' : Q ≤ 1+1/32)
    (d : ℕ) (hh : h < k) (h₁ : k-2 ≤ k') (h₂ : k' ≤ k) (h₃ : h' ≤ h) :
    potential Q d k' h' ≤ collision Q d k h := by
  have hw := weight_nonneg k
  have hx := sub_nonneg.mpr hq
  rcases Nat.eq_zero_or_pos k' with rfl|hp
  · rw [potential_zero,collision]
    exact add_nonneg (potential_nonneg hq _ _ _) (by positivity)
  have hp' : 0 < (k':ℝ) := Nat.cast_pos.mpr hp
  have hm : weight k' ≤ weight k * ((k:ℝ)/k') := by
    rw [← mul_div_assoc,le_div_iff₀ hp',mul_comm,mul_comm (weight k)]
    exact weight_mul_mono h₂
  have hq₁ : (k:ℝ) ≤ 3*k' := by exact_mod_cast (show k ≤ 3*k' by omega)
  have hq₂ : (k:ℝ)-k' ≤ 2 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show k ≤ 2+k' by omega)
  have ht := collision_factor hp' (Nat.cast_le.mpr h₂) hq₁ hq₂
    (Nat.cast_nonneg h) (Nat.cast_le.mpr hh.le) hx (by linarith only [hq'])
  calc
    _ = weight k' * (1+(Q-1)*h'/k') * Q^d := by unfold potential; ring
    _ ≤ weight k * ((k:ℝ)/k') * (1+(Q-1)*h/k') * Q^d := by
      have := weight_nonneg k'
      gcongr
    _ ≤ weight k * (1+(Q-1)*h/k+16/k) * Q^d := by
      rw [mul_assoc (weight k)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hw) (by positivity)
    _ = collision Q d k h := by unfold collision potential; ring

end

end CliqueSubdivisions.Short
