module

public import SparseColours.DenseInterleave
public import SparseColours.FiniteSplit
public import SparseColours.TransferMean
public import Mathlib.Data.Nat.Choose.Bounds

/-! Lower bounds for the number of admissible sequences inside and outside
a small set of vertices. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Dense

open Occ
open Real (exp)

variable {n m k Γ L s r R q : ℕ}

private lemma count_lower {V : Type} [Fintype V] {p : ℝ} (hp : 0 ≤ p)
    (h : p ≤ 2 * (lengthAll V:ℝ) - 2 * L) : p^L ≤ allowed V L := by
  induction L with
  | zero => simp [allowed, fresh_empty]
  | succ L ih =>
    rw [Nat.cast_succ] at h
    have hd : p ≤ 2 * (lengthAll V:ℝ) - 2 * L := by linarith only [h]
    have hl : L ≤ lengthAll V := by
      exact_mod_cast (show (L:ℝ) ≤ lengthAll V by linarith only [hd,hp])
    rw [pow_succ, allowed_succ hl]
    exact mul_le_mul (ih hd) hd hp (allowed_pos hl).le

private lemma allowed_le_words (V : Type) [Fintype V] (m : ℕ) : allowed V m ≤ words V m :=
  Nat.cast_le.mpr (Fintype.card_subtype_le _)

private lemma count_upper (n m : ℕ) : allowed (Fin n) m ≤ ((n:ℝ)^2)^m := by
  refine (allowed_le_words (Fin n) m).trans ?_
  rw [words, Fintype.card_fun, Fintype.card_fin, pair_twice, Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  simp only [lengthAll, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_choose_two]
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

private lemma count_inside (hk : 4*Γ+4 ≤ k) (hl : L ≤ Γ*k) :
    ((k:ℝ)^2/2)^L ≤ allowed (Fin k) L := by
  apply count_lower (by positivity)
  have h : 4*(Γ:ℝ)+4 ≤ k := by exact_mod_cast hk
  have ht : (L:ℝ) ≤ Γ*(k:ℝ) := by exact_mod_cast hl
  rw [lengthAll, Fintype.card_fin, Nat.cast_choose_two]
  linarith only [ht, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k), Nat.cast_nonneg (α:=ℝ) k]

private lemma outside_step (hk : 1 ≤ k) (hn : 12*k ≤ n) (hs : s ≤ n) :
    exp (-(12*(k:ℝ)/n)) * (n:ℝ)^2 ≤ 2 * (lengthAll (Fin (n-k)):ℝ) - 2 * s := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn' : 12*(k:ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (s:ℝ) ≤ n := by exact_mod_cast hs
  have hl : 0 ≤ (n:ℝ)^2 - 6*k*n := by
    linarith only [mul_le_mul_of_nonneg_right hn' hp.le, sq_nonneg (n:ℝ)]
  calc
    _ ≤ (n:ℝ)^2 - 6*k*n := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hl)
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg k)]
    _ ≤ _ := by
      rw [lengthAll, Fintype.card_fin, Nat.cast_choose_two, Nat.cast_sub (by omega)]
      linarith only [sq_nonneg (k:ℝ), hk', hp, hs', mul_le_mul_of_nonneg_right hk' hp.le]

private lemma count_outside (hk : 1 ≤ k) (hn : 12*k ≤ n) (hs : s ≤ n) :
    exp (-(12*(k:ℝ))) * ((n:ℝ)^2)^s ≤ allowed (Fin (n-k)) s := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs' : (s:ℝ) ≤ n := by exact_mod_cast hs
  refine le_trans ?_ (count_lower (by positivity) (outside_step hk hn hs))
  rw [mul_pow, ← Real.exp_natCast_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  field_simp
  exact neg_le_neg hs'

private lemma count_slots (hL : 0 < L) (hl : 2*L ≤ m) :
    ((m:ℝ)/(2*L))^L ≤ m.choose L := by
  have hf : (L.factorial:ℝ) ≤ (L:ℝ)^L := by exact_mod_cast Nat.factorial_le_pow L
  have hm : (m:ℝ)/2 ≤ ↑(m+1-L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have ht : 2*(L:ℝ) ≤ m := by exact_mod_cast hl
    linarith only [ht]
  rw [← div_div, div_pow]
  exact (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm L)
    (by positivity) hf).trans (Nat.pow_le_choose L m)

/-- The internal and external edges each stay within their own vertex set.
The choice of internal slots restores a factor of order (m/L)^L. -/
lemma confined [NeZero q] (hr : r ≤ R) (hk : 4*Γ+4 ≤ k) (hn : 12*k ≤ n)
    (hL : 0 < L) (hΓ : L ≤ Γ*k) (hl : 2*L ≤ m) (hm : m ≤ n) (hv : m ≤ n.choose 2)
    (hf : 1/2 ≤ failureProb (Fin k) q R L) :
    1/2 * exp (-(12*(k:ℝ))) * ((m:ℝ)/(2*L) * ((k:ℝ)^2/2) / (n:ℝ)^2)^L ≤
      failureProb (Fin n) q r m := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : L ≤ lengthAll (Fin k) := by
    rw [lengthAll, Fintype.card_fin]
    exact hΓ.trans (many_edges (by omega)).le
  have ht : m ≤ lengthAll (Fin n) := by simpa [lengthAll]
  let e := finSplit (show k + (n-k) = n by omega)
  have hc := interleave_count e q hr ha ht
  have hx := mul_le_mul (count_slots hL hl) (count_outside (by omega : 1 ≤ k) hn
    (by omega : m-L ≤ n)) (by positivity) (by positivity)
  have hy := mul_le_mul (count_inside hk hΓ) hf (by norm_num) (allowed_pos ha).le
  apply le_of_mul_le_mul_left _ (allowed_pos ht)
  refine (mul_le_mul_of_nonneg_right (count_upper n m) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul hx hy (by positivity)
    (mul_nonneg (by positivity) (Nat.cast_nonneg _))).trans hc)
  rw [div_pow, mul_pow ((m:ℝ)/(2*L)), show ((n:ℝ)^2)^m =
    ((n:ℝ)^2)^(m-L) * ((n:ℝ)^2)^L by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  field_simp

end SparseColours.Dense
