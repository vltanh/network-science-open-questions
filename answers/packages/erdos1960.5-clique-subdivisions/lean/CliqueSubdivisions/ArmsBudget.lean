module

public import CliqueSubdivisions.ArmsSchedule

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {D A B k : ℕ}

def risk (D k : ℕ) := 1024*((D:ℝ)+1)^6/k
def chance (D k : ℕ) := 32*((D:ℝ)+1)^3/(k:ℝ)^3

lemma k_pos (hk : 65536*(D+1)^4 ≤ k) : 0 < k := lt_of_lt_of_le (by positivity) hk

lemma work_le (hk : 0 < k) (ha : A ≤ (D+1)^2) : work A k ≤ 6*(D+1)^2*k^4 := by
  have h : k^2 ≤ k^4 := Nat.pow_le_pow_right hk (by omega)
  unfold work
  rw [← mul_add, show 6*(D+1)^2*k^4 = (D+1)^2*(6*k^4) by ring]
  exact Nat.mul_le_mul ha (by omega)

private lemma room (hk : 65536*(D+1)^4 ≤ k) (ha : A ≤ (D+1)^2) (hb : k^7 ≤ B) :
    4 * work A k + 4 ≤ B := by
  have hp := k_pos hk
  have h₁ : (D+1)^2 ≤ (D+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 24*(D+1)^2 + 4 ≤ k^3 := by
    have h := Nat.pow_le_pow_right hp (show 1 ≤ 3 by omega)
    rw [pow_one] at h
    have : 0 < (D+1)^2 := by positivity
    omega
  have h := Nat.mul_le_mul_right (k^4) h₂
  rw [← pow_add, add_mul] at h
  have hf : 0 < k^4 := by positivity
  have hn := work_le hp ha
  rw [mul_assoc 6] at hn
  rw [mul_assoc 24] at h
  change 24 * ((D+1)^2*k^4) + 4*k^4 ≤ k^7 at h
  omega

private lemma exposure (hk : 0 < k) (ha : A ≤ (D+1)^2) (hb : k^7 ≤ B) :
    4 * (D:ℝ) * (A+(work A k:ℝ)) ≤ B * chance D k := by
  have h₁ : A ≤ (D+1)^2 * k^4 := ha.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : A + work A k ≤ 7*(D+1)^2 * k^4 := by
    have hw := work_le hk ha
    rw [mul_assoc 6] at hw
    rw [mul_assoc 7]
    omega
  have h₃ : (A:ℝ) + work A k ≤ 7*((D:ℝ)+1)^2 * k^4 := by exact_mod_cast h₂
  calc
    _ ≤ 4 * ((D:ℝ)+1) * (7*((D:ℝ)+1)^2 * k^4) := by
      exact mul_le_mul (by linarith) h₃ (by positivity) (by positivity)
    _ = 28 * ((D:ℝ)+1)^3 * k^4 := by ring
    _ ≤ 32 * ((D:ℝ)+1)^3 * k^4 := by gcongr; norm_num
    _ = (k:ℝ)^7 * chance D k := by unfold chance; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by unfold chance; positivity)

lemma budget (hk : 65536*(D+1)^4 ≤ k) (ha : A ≤ (D+1)^2) (hb : k^7 ≤ B) :
    Budget D A B (work A k) (chance D k) :=
  ⟨room hk ha hb,exposure (k_pos hk) ha hb,by unfold chance; positivity⟩

lemma risk_le (hk : 0 < k) (ha : A ≤ (D+1)^2) :
    overhead A k (chance D k) ≤ risk D k := by
  have ha' : (A:ℝ) ≤ ((D:ℝ)+1)^2 := by exact_mod_cast ha
  have hd : 1 ≤ (D:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have h₁ : (A:ℝ)*A ≤ ((D:ℝ)+1)^6 := by
    exact (mul_self_le_mul_self (by positivity) ha').trans
      (by rw [← sq, ← pow_mul]; exact pow_le_pow_right₀ hd (by norm_num))
  have h₂ : (A:ℝ)*((D:ℝ)+1)^3 ≤ ((D:ℝ)+1)^6 := by
    exact (mul_le_mul_of_nonneg_right ha' (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ hd (by norm_num))
  unfold overhead price risk chance
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg k),
    show 0 ≤ ((D:ℝ)+1)^6*k by positivity]

lemma risk_nonneg (D k : ℕ) : 0 ≤ risk D k := by unfold risk; positivity

lemma risk_decreases {l : ℕ} (hk : 0 < k) (hle : k ≤ l) : risk D l ≤ risk D k :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hle)

end

end CliqueSubdivisions.Arms
