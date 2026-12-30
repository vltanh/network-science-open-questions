module

public import SparseColours.ObstructionEmbedding
public import Mathlib.Data.Fin.Embedding

/-! Probability of a failed prefix confined to a prescribed vertex set. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Obstruction

open Occ

variable {k n u j L Γ q r : ℕ}

private lemma available_ratio (hn : 0 < n) (hk : 4*Γ+4 ≤ k)
    (hu : 4*u ≤ k) (hj : j ≤ Γ*k) :
    (2*(u:ℝ)/n)^2 * (2 * (lengthAll (Fin n):ℝ) - 2*j) ≤
      2 * (lengthAll (Fin k):ℝ) - 2*j := by
  simp only [lengthAll,Fintype.card_fin,Nat.cast_choose_two]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : 4*(Γ:ℝ)+4 ≤ k := by exact_mod_cast hk
  have hu' : 4*(u:ℝ) ≤ k := by exact_mod_cast hu
  have hj' : (j:ℝ) ≤ Γ*(k:ℝ) := by exact_mod_cast hj
  calc
    _ ≤ (2*(u:ℝ)/n)^2 * (n:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [hn',Nat.cast_nonneg (α:=ℝ) j]
    _ = (2*(u:ℝ))^2 := by field_simp
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg k),
        pow_le_pow_left₀ (by positivity) hu' 2,hj',Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]

private lemma prefix_ratio (hn : 0 < n) (hk : 4*Γ+4 ≤ k)
    (hu : 4*u ≤ k) (hl : L ≤ Γ*k) (ha : L ≤ lengthAll (Fin k))
    (hv : L ≤ lengthAll (Fin n)) :
    (allowed (Fin n) L) * ((2*(u:ℝ)/n)^2)^L ≤ allowed (Fin k) L := by
  induction L with
  | zero => simp [allowed,fresh_empty]
  | succ L ih =>
    have ha' : L ≤ lengthAll (Fin k) := by omega
    have hv' : L ≤ lengthAll (Fin n) := by omega
    have hl' : L ≤ Γ*k := by omega
    rw [allowed_succ hv',allowed_succ ha',pow_succ]
    have hn' : (L:ℝ) ≤ lengthAll (Fin n) := by exact_mod_cast hv'
    have hf : 0 ≤ 2*(lengthAll (Fin n):ℝ) - 2*L := by linarith only [hn']
    refine le_trans (le_of_eq ?_) (mul_le_mul (ih hl' ha' hv') (available_ratio hn hk hu hl')
      (mul_nonneg (sq_nonneg _) hf) (allowed_pos ha').le)
    ring

private lemma remove_half (hL : 1 ≤ L) (n u : ℕ) :
    ((u:ℝ)/n)^(2*L) ≤ ((2*(u:ℝ)/n)^2)^L * (1/2) := by
  rw [pow_mul,mul_div_assoc,mul_pow,mul_pow]
  have h : (2:ℝ) ≤ ((2:ℝ)^2)^L := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2^2) hL
    linarith only [this]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (((u:ℝ)/n)^2)^L)]

/-- At least half the prefixes at this length exceed the budget on the smaller
vertex set, by the survival estimate without replacement. -/
private lemma half_fail [NeZero q] (hq : 2*q ≤ k) (hr : r ≤ k)
    (hl : longCap q 1 * k ≤ L) (ha : L ≤ lengthAll (Fin k)) :
    1/2 ≤ failureProb (Fin k) q r L := by
  have hs := full_fresh_tail (V:=Fin k) (R:=1) (m:=L) q (by simpa)
    (r:=r) (by simpa) (by simpa) ha
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ht : 16*(q:ℝ) ≤ L := by
    have hp : 1 ≤ k := by have := NeZero.pos q; omega
    exact_mod_cast (show 16*q ≤ L from (Nat.le_mul_of_pos_right _
      (by omega : 0 < q+1+1)).trans ((Nat.le_mul_of_pos_right _ hp).trans hl))
  have he : Real.exp (-(Occ.slope q) * L) ≤ 1/2 := by
    refine (Real.exp_le_exp.mpr (show -(Occ.slope q) * L ≤ -1 by
      unfold Occ.slope
      field_simp
      linarith only [ht])).trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  rw [failure_formula q r ha,survivesAt]
  linarith only [hs,he]

/-- A fixed small vertex set can absorb the whole prefix and force failure.
Here u is a lower scale for its size, with k at least four times u. -/
lemma small_set [NeZero q] (hn : 0 < n) (hk : 4*Γ+4 ≤ k)
    (hu : 4*u ≤ k) (hl : L ≤ Γ*k) (hL : 1 ≤ L) (ha : L ≤ lengthAll (Fin k))
    (hv : L ≤ lengthAll (Fin n)) (hkn : k ≤ n)
    (hq : 2*q ≤ k) (hr : r ≤ k) (hcap : longCap q 1 * k ≤ L) :
    ((u:ℝ)/n)^(2*L) ≤ failureProb (Fin n) q r L := by
  have h := half_fail hq hr hcap ha
  have hp := prefix_ratio hn hk hu hl ha hv
  refine (remove_half hL n u).trans ?_
  apply le_of_mul_le_mul_left _ (allowed_pos hv)
  rw [← mul_assoc]
  exact (mul_le_mul hp h (by norm_num) (allowed_pos ha).le).trans
    (failure_embed q r (Fin.castLEEmb hkn) ha hv)

end SparseColours.Obstruction
