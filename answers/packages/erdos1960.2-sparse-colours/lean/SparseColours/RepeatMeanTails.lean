module

public import SparseColours.RepeatMeanMoment
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Tail estimates for the uncapped means in both sampling schemes. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.RepeatMean

open Occ
open Real (exp)

variable {L n q r R : ℕ} [NeZero q] {s : ℝ}

private lemma exponential_tail (hs : 0 < s) (hn : 1 ≤ n) (hl : n ≤ L) :
    ((n.choose 2:ℝ)+1) * exp (-s*L) ≤ (12/s^3) / n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hL : (n:ℝ) ≤ L := by exact_mod_cast hl
  have h₁ : ((n.choose 2:ℝ)+1) ≤ 2*(n:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [hn']
  have h₂ : (s * (n:ℝ))^3 / 6 ≤ exp (s*L) := by
    apply le_trans _ (Real.exp_monotone (mul_le_mul_of_nonneg_left hL hs.le))
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ s*n) 3
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  refine le_trans (div_le_div₀ (by positivity) h₁ (by positivity) h₂) ?_
  have hp : 0 < (n:ℝ) := by positivity
  exact le_of_eq (by field_simp; ring)

private lemma remaining_draws {f : ℕ → ℝ} (hs : 0 < s) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, L ≤ i → f i ≤ exp (-s*i)) :
    Summable f ∧ |(∑' i, f i) - ∑ i ∈ range (L+1), f i| ≤
      exp (-s*L) * (1-exp (-s))⁻¹ := by
  have he : exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).mul_left (exp (-s*L))
  have hx (i : ℕ) : f (i+(L+1)) ≤ exp (-s*L) * exp (-s)^i := by
    refine (h _ (by omega)).trans ?_
    rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [hs]
  have ht := Summable.of_nonneg_of_le (fun i => h₀ (i+(L+1))) hx hg.summable
  have ha := (summable_nat_add_iff (f:=f) (L+1)).mp ht
  refine ⟨ha,?_⟩
  rw [← ha.sum_add_tsum_nat_add (L+1),add_sub_cancel_left,abs_of_nonneg
    (tsum_nonneg fun _ => h₀ _)]
  exact (ht.tsum_le_tsum hx hg.summable).trans_eq hg.tsum_eq

/-- The exponential tails control both the lost mass beyond L and the
possible contribution at the sentinel index of the simple process. -/
lemma tails (q : ℕ) [NeZero q] :
    ∃ A : ℝ, 0 < A ∧ ∀ {R n r L : ℕ}, 2*q ≤ n → r ≤ R*n →
      n ≤ L → longCap q R * n ≤ L → L ≤ n.choose 2 →
      HasSum (drawSurvival q n r) (drawMean q n r) ∧
      |drawMean q n r - ∑ m ∈ range (L+1), drawSurvival q n r m| ≤ A/n ∧
      ((n.choose 2:ℝ)+1) * simpleSuccess q n r L ≤ A/n ∧
      drawSurvival q n r L ≤ A/n := by
  let s := Occ.slope q
  have hs : 0 < s := slope_pos q
  let a := 12/s^3
  have ha : 0 < a := by unfold a; positivity
  let b := (1-exp (-s))⁻¹
  have hb : 0 < b := inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)))
  refine ⟨max a (a*b), lt_max_of_lt_left ha, ?_⟩
  intro R n r L hn hr hl hL hsize
  have hn' : 2*q ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin]
  have hr' : r ≤ R * Fintype.card (Fin n) := by simpa only [Fintype.card_fin]
  have hL' : longCap q R * Fintype.card (Fin n) ≤ L := by simpa only [Fintype.card_fin]
  have hsize' : L ≤ lengthAll (Fin n) := by simpa only [lengthAll,Fintype.card_fin]
  have h (i : ℕ) (hi : L ≤ i) : drawSurvival q n r i ≤ exp (-s*i) := by
    have ht := full_tail q hn' hr' (hL'.trans hi)
    rw [last_avg] at ht
    exact ht
  have h' : simpleSuccess q n r L ≤ exp (-s*L) := by
    rw [simpleSuccess,failure_formula q r hsize',sub_sub_cancel]
    exact full_fresh_tail q hn' hr' hL' hsize'
  have hq := NeZero.pos q
  have hx : ((n.choose 2:ℝ)+1) * exp (-s*L) ≤ a/n := exponential_tail hs (by omega) hl
  have hy : exp (-s*L) ≤ a/n := (le_mul_of_one_le_left (Real.exp_pos _).le
    (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hx
  obtain ⟨hf, ht⟩ := remaining_draws hs (fun i => iid_good_nn q r n i) h
  have ha' := div_le_div_of_nonneg_right (le_max_left a (a*b)) (Nat.cast_nonneg n)
  refine ⟨hf.hasSum, ht.trans ?_, (mul_le_mul_of_nonneg_left h' (by positivity)).trans
    (hx.trans ha'),(h L le_rfl).trans (hy.trans ha')⟩
  refine (mul_le_mul_of_nonneg_right hy hb.le).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end SparseColours.RepeatMean
