module

public import SparseColours.RepeatMass
public import SparseColours.TransferMean

/-! Uniform control by adjacent masses in the independent model. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open SparseColours.Occ

variable {n k d m Γ : ℕ} (q : ℕ) [NeZero q] (r : ℕ)

def masses (q : ℕ) [NeZero q] (n r m : ℕ) :=
  nextMass q n r (m-1) + nextMass q n (r-1) (m-2)

lemma masses_nn (hn : 2 ≤ n) (m : ℕ) : 0 ≤ masses q n r m :=
  add_nonneg (next_nonneg _ _ hn _) (next_nonneg _ _ hn _)

lemma one_change (hn : 2 ≤ n) (hN : 2*(Γ*n) < n.choose 2) (hd : k+d ≤ Γ*n) :
    (n.choose 2:ℝ) * |mixedSurvival q n r k (d+1) - mixedSurvival q n r (k+1) d| ≤
      2 * penalty Γ * ↑(Γ*n) * masses q n r (k+d+1) := by
  have hk : k < n.choose 2 := by omega
  have hΓ : k ≤ Γ*n := by omega
  let S := mixedSurvival q n r
  let A := S k (d+1) - S (k+1) d
  let N : ℝ := n.choose 2
  let D := S k d - S k (d+1)
  have hS := repeat_step Γ n hn q r k d hk hΓ
  let B := (k:ℝ) * (S k d - S (k+1) d) - N*A
  have h₀ : 0 ≤ B := hS.1
  have h₁ : B ≤ penalty Γ * r *
      (drawSurvival q n r (k+d) - drawSurvival q n (r-1) (k+d)) := hS.2
  have h₂ : 0 ≤ D ∧ D ≤ penalty Γ * nextMass q n r (k+d) :=
    mixed_loss q r hn hk hΓ d
  have hp : 0 < penalty Γ := Real.exp_pos _
  have h₃ : B ≤ penalty Γ * ↑(Γ*n) * nextMass q n (r-1) (k+d-1) := by
    rw [mul_assoc] at h₁
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      ((stage_mass q r hn (k+d)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
        (next_nonneg _ _ hn _))) hp.le)
  have h₄ : k * D ≤ penalty Γ * ↑(Γ*n) * nextMass q n r (k+d) := by
    rw [mul_comm (penalty Γ),mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hΓ) h₂.2 h₂.1 (by positivity)
  have hb : (N-k)*A = k * D - B := by unfold B A D; ring
  have h₅ : N * |A| ≤ 2 * |k * D - B| := by
    rw [← hb,abs_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hl : 2*(k:ℝ) ≤ N := by
      unfold N
      exact_mod_cast (show 2*k ≤ n.choose 2 by omega)
    linarith only [hl,le_abs_self (N-k)]
  refine h₅.trans ?_
  rw [masses,Nat.add_sub_cancel,show k+d+1-2=k+d-1 by omega]
  have hx := abs_sub (k*D) B
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h₂.1),abs_of_nonneg h₀] at hx
  linarith only [hx,h₃,h₄]

lemma diagonal (hn : 2 ≤ n) (hN : 2*(Γ*n) < n.choose 2) (hd : k+d ≤ Γ*n) :
    (n.choose 2:ℝ) * |mixedSurvival q n r k d - (1 - failureProb (Fin n) q r (k+d))| ≤
      d * (2 * penalty Γ * ↑(Γ*n) * masses q n r (k+d)) := by
  induction d generalizing k with
  | zero =>
    rw [mixed_simple q r (show k ≤ n.choose 2 by omega)]
    simp
  | succ d ih =>
    have hi := ih (k:=k+1) (by omega)
    have h := one_change q r hn hN (show k+d ≤ Γ*n by omega)
    rw [Nat.succ_add] at hi
    rw [Nat.add_succ,Nat.cast_succ,add_mul,one_mul]
    refine (mul_le_mul_of_nonneg_left
      (abs_sub_le _ (mixedSurvival q n r (k+1) d) _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add,add_comm]
    exact add_le_add hi h

lemma mass_error (hn : 2 ≤ n) (hN : 2*(Γ*n) < n.choose 2) (hd : k+d ≤ Γ*n) :
    |mixedSurvival q n r k d - (1 - failureProb (Fin n) q r (k+d))| ≤
      (8 * (Γ:ℝ)^2 * penalty Γ) * masses q n r (k+d) := by
  have hp : 0 < penalty Γ := Real.exp_pos _
  have ht := masses_nn q r hn (k+d)
  have h : (↑(Γ*n):ℝ)^2 ≤ 4 * (Γ:ℝ)^2 * (n.choose 2:ℝ) := by
    have he := cap_size (V:=Fin n) (Γ:=Γ) (L:=Γ*n) (by simpa) (by simp)
    simpa [lengthAll] using he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n.choose 2 from Nat.cast_pos.mpr (by omega))
  refine (diagonal q r hn hN hd).trans ?_
  have hh := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show d ≤ Γ*n by omega) : (d:ℝ) ≤ ↑(Γ*n))
    (show 0 ≤ 2 * penalty Γ * (↑(Γ*n):ℝ) * masses q n r (k+d) by positivity)
  have hh' := mul_le_mul_of_nonneg_right h (mul_nonneg hp.le ht)
  linarith only [hh,hh']

end SparseColours.Repeated
