module

public import CliqueSubdivisions.ArmsLaw

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {Ω I : Type} [DecidableEq I]
variable {H : Finset Ω} {R X Y : Finset I} {M : Ω → I → I}

lemma card_lower (R : Finset I) (i j : I) : R.card ≤ (rest R i j).card + 2 := by
  have hl (s : Finset I) (a : I) : s.card ≤ (s.erase a).card + 1 := by
    by_cases h : a ∈ s
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  have h₁ := hl R i
  have h₂ := hl (R.erase i) j
  unfold rest
  omega

private lemma gap_step {B L r y t : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    (hr : 0 < r) (hr' : r ≤ B) (hy : L ≤ y) (ht : 0 ≤ t) :
    (r-y) * (B / (B+t*L)) ≤ r * (B / (B+(t+1)*L)) := by
  have h₁ : r * L ≤ y * (B+(t+1)*L) :=
    (mul_comm _ _).le.trans (mul_le_mul hy (hr'.trans
      (le_add_of_nonneg_right (by positivity))) hr.le (hL.trans hy))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hB.le]

def Miss (M : Ω → I → I) (X Y : Finset I) (ω : Ω) := ∀ i ∈ X, M ω i ∉ Y

lemma gap (t : ℕ) {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    (h : Law M H R) (hR : (R.card:ℝ) ≤ B) (hX : X ⊆ R) (hY : Y ⊆ R)
    (hXY : Disjoint X Y) (hx : 2*t ≤ X.card) (hy : L ≤ Y.card) :
    mass H (Miss M X Y) ≤ H.card * (B / (B+t*L)) := by
  induction t generalizing R H X with
  | zero => simpa [hB.ne'] using mass_le H (Miss M X Y)
  | succ t ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
    have hiR := hX hi
    have hiY := disjoint_left.mp hXY hi
    have hYr : Y ⊆ R.erase i := subset_erase.mpr ⟨hY,hiY⟩
    have hc := card_le_card hX
    have hr : 0 < (R.erase i).card := by rw [card_erase_of_mem hiR]; omega
    let C := B / (B+t*L)
    apply h.bound hiR hr _ (fun j => if j ∈ Y then 0 else C)
    · intro j hj
      by_cases hjY : j ∈ Y
      · rw [ite_eq_left hjY,mul_zero]
        exact (mass_zero (fun ω hω he => he i hi ((child_iff.mp hω).2.symm ▸ hjY))).le
      rw [ite_eq_right hjY]
      have hrX : rest X i j ⊆ rest R i j :=
        erase_subset_erase _ (erase_subset_erase _ hX)
      have hrY : Y ⊆ rest R i j := subset_erase.mpr ⟨hYr,hjY⟩
      have hsub : rest X i j ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
      have hr' : ((rest R i j).card:ℝ) ≤ B :=
        le_trans (by exact_mod_cast (Nat.le_of_add_right_le (rest_card hiR hj).le)) hR
      refine le_trans (mass_mono ?_) (ih (h.child_law hiR hj) hr' hrX hrY
        (Disjoint.mono_left hsub hXY) (by have := card_lower X i j; omega))
      exact fun _ _ he i hi => he i (hsub hi)
    · have he : ∑ j ∈ R.erase i, (if j ∈ Y then 0 else C) =
          (((R.erase i).card:ℝ) - Y.card) * C := by
        rw [sum_ite, sum_const_zero,zero_add,sum_const,nsmul_eq_mul,← Nat.cast_sub (card_le_card hYr)]
        congr 2
        rw [← card_sdiff_of_subset hYr]
        congr 1
        ext j
        simp
      rw [he,Nat.cast_succ]
      exact gap_step hB hL (Nat.cast_pos.mpr hr)
        ((Nat.cast_le.mpr (card_erase_le (s := R) (a := i))).trans hR) hy (Nat.cast_nonneg t)

end

end CliqueSubdivisions.Arms
