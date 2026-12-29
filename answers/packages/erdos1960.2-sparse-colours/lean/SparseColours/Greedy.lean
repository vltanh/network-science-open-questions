module

public import SparseColours.ColourBans

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {a n q m : ℕ} [NeZero q] {c : ℝ}

open Filter Topology

def price (a : ℕ) (c : ℝ) (n : ℕ) := ((a:ℝ)-1)/(2*c*n*(n-1))

lemma price_nn (ha : 2 ≤ a) (hn : a ≤ n) (hc : 0 < c) : 0 ≤ price a c n := by
  have hh : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact div_nonneg (sub_nonneg.mpr hh) (mul_nonneg (by positivity) (sub_nonneg.mpr ht))

lemma price_step (a : ℕ) (hc : 0 < c) (hn : 2 ≤ n) :
    price a c n * ratio (Pair (Fin n)) (Pair (Fin (n+1))) = price a c (n+1) := by
  have h₀ : 0 < (n:ℝ)-1 := by
    have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  simp only [price,ratio,pair_normalise,Fintype.card_fin,Nat.cast_succ,add_sub_cancel_right]
  field_simp

lemma price_end (hc : 0 < c) (ha : 2 ≤ a) (hm : c*a < m) : 1/2 ≤ price a c a * m := by
  have h₀ : 0 < (a:ℝ)-1 := by
    have ht : 2 ≤ (a:ℝ) := by exact_mod_cast ha
    linarith
  unfold price
  field_simp
  rw [mul_comm]; exact hm.le

def sparseEnough (q : ℕ) [NeZero q] (c : ℝ) (a : ℕ) : Prop :=
  ∀ n m : ℕ, a ≤ n → (m:ℝ) ≤ c*n → 1/2 ≤ iidGood q n 0 m

lemma ordinary_base (h : sparseEnough q c a) (ha : 2 ≤ a) (hn : a ≤ n)
    (hc : 0 < c) (S : Finset (Fin n)) (hm : (m:ℝ) ≤ c*n) :
    1/2 - price a c n * m ≤ draws (allowedWith q S) m 0 := by
  refine le_trans (sub_le_self _ (mul_nonneg (price_nn ha hn hc) (Nat.cast_nonneg m))) ?_
  exact (h n m hn hm).trans (draws_le (allowed_lower _ S) m 0)

lemma use_last (h : sparseEnough q c a) (hc : 0 < c) (ha : 2 ≤ a) (hn : a ≤ n)
    (S : Finset (Fin n)) (hm : (m:ℝ) + #S ≤ (c+1)*a) :
    1/2 - price a c n * m ≤ draws (allowedWith q S) m 0 := by
  induction n,hn using Nat.le_induction generalizing m with
  | base =>
    rcases le_or_gt (m:ℝ) (c*a) with he|he
    · exact ordinary_base h ha le_rfl hc S he
    exact (sub_nonpos.mpr (price_end hc ha he)).trans (draws_nonneg (allowed_nn q S) _ _)
  | succ n hn ih =>
    have hk : 2 ≤ n := by omega
    by_cases hs : S = univ
    · apply ordinary_base h ha (by omega) hc S
      rw [hs,card_univ,Fintype.card_fin] at hm
      have ht : (a:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (show a ≤ n+1 by omega)
      linarith only [hm,mul_le_mul_of_nonneg_left ht (show 0 ≤ c+1 by positivity)]
    obtain ⟨u,hu⟩ : ∃ u, u ∉ S := by
      by_contra! hh
      exact hs (eq_univ_of_forall hh)
    have := pair_nonempty (V:=Fin n) (by simpa)
    have := pair_nonempty (V:=Fin (n+1)) (by simp; omega)
    rw [← price_step a hc hk,mul_assoc]
    refine thinning _ _ (embed_inj u) _ _ _ ?_
    intro i x hx he
    have hl : (i:ℝ) + #(forbid u S x) ≤ (c+1)*a := by
      refine le_trans ?_ hm
      exact_mod_cast (show i + #(forbid u S x) ≤ m + #S by have := forbid_size u S x; omega)
    exact (ih (forbid u S x) hl).trans (draws_le (restore_root q hu he) i 0)

lemma greedy_bound (h : sparseEnough q c a) (hc : 0 < c) (ha : 2 ≤ a) (hn : a ≤ n)
    (hm : (m:ℝ) ≤ (c+1)*a) :
    1/2 - price a c n * m ≤ iidGood (q+1) n 0 m := by
  refine le_trans ?_ (draws_le (allowed_upper q ∅) _ _)
  exact use_last h hc ha hn ∅ (by simpa)

end SparseColours.Occ
