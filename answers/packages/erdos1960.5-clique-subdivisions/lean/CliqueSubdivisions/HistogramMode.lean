module

public import CliqueSubdivisions.HistogramProduct

@[expose] public section

namespace CliqueSubdivisions.Histogram

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Poisson mass relative to a mode. -/
def ratio (l : ℝ) (k : ℕ) := poissonAtom l k / poissonAtom l ⌊l⌋₊

lemma ratio_mode {l : ℝ} (hl : 0 < l) : ratio l ⌊l⌋₊ = 1 :=
  div_self (atom_pos hl _).ne'

lemma ratio_nonneg {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 ≤ ratio l k :=
  div_nonneg (atom_nonneg hl.le _) (atom_nonneg hl.le _)

private lemma ratio_step (l : ℝ) (k : ℕ) :
    ratio l (k+1) * (k+1 : ℝ) = ratio l k * l := by
  rw [ratio, ratio, div_mul_eq_mul_div, div_mul_eq_mul_div, atom_step]

private lemma ratio_lower {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : k ≤ ⌊l⌋₊) :
    ratio l k ≤ 1 ∧ (1-ratio l k)*l ≤ ((k:ℝ)-l)^2 := by
  induction hk using Nat.decreasingInduction with
  | self => simp [ratio_mode hl, sq_nonneg]
  | of_succ k hk ih =>
    have hkl : (k:ℝ)+1 ≤ l := by
      have he : (↑(k+1):ℝ) ≤ (↑⌊l⌋₊:ℝ) := Nat.cast_le.mpr hk
      push_cast at he
      exact he.trans (Nat.floor_le hl.le)
    have hstep := ratio_step l k
    have hr := mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ (k:ℝ)+1 by positivity)
    have hd := mul_le_of_le_one_right (sub_nonneg.mpr hkl) ih.1
    have hb := ih.2
    push_cast at hb
    constructor
    · apply le_of_mul_le_mul_right _ hl
      linarith only [hr, hstep, hkl]
    · linarith only [hstep, hb, hd, hkl]

private lemma ratio_upper {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : ⌊l⌋₊ ≤ k) :
    ratio l k ≤ 1 ∧ (1-ratio l k)*l ≤ ((k:ℝ)-l)^2+1 := by
  induction k, hk using Nat.le_induction with
  | base => simp [ratio_mode hl]; positivity
  | succ k hk ih =>
    have hlk : l < (k:ℝ)+1 :=
      (Nat.lt_floor_add_one l).trans_le (add_le_add_left (Nat.cast_le.mpr hk) _)
    have hstep := ratio_step l k
    have hr : ratio l (k+1) ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
      linarith only [hstep, hlk, mul_le_mul_of_nonneg_right ih.1 hl.le]
    refine ⟨hr, ?_⟩
    have hd := mul_le_of_le_one_right (sub_nonneg.mpr hlk.le) hr
    push_cast
    rcases hk.eq_or_lt with he|he
    · subst k
      rw [ratio_mode hl] at hstep
      linarith only [hstep, hd, Nat.floor_le hl.le, sq_nonneg ((↑⌊l⌋₊:ℝ)+1-l)]
    have hkl : l < (k:ℝ) := by
      refine (Nat.lt_floor_add_one l).trans_le ?_
      exact_mod_cast he
    linarith only [hstep, hd, hkl, ih.2]

lemma ratio_bounds {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ratio l k ≤ 1 ∧ 1-ratio l k ≤ (((k:ℝ)-l)^2+1) / l := by
  rw [le_div_iff₀ hl]
  rcases le_total k ⌊l⌋₊ with hk|hk
  · obtain ⟨h₁,h₂⟩ := ratio_lower hl hk
    exact ⟨h₁, by linarith only [h₂]⟩
  exact ratio_upper hl hk

/-- A required count below zero has zero likelihood. -/
def lowLikelihood (l : ℝ) (k t : ℕ) :=
  if t ≤ k then ratio l (k-t) else 0

lemma low_bounds {l : ℝ} (hl : 0 < l) (k t : ℕ) :
    0 ≤ lowLikelihood l k t ∧ lowLikelihood l k t ≤ 1 ∧
      1-lowLikelihood l k t ≤ (((k:ℝ)-t-l)^2+1) / l := by
  unfold lowLikelihood
  split
  · rename_i h
    have hb := ratio_bounds hl (k-t)
    rw [Nat.cast_sub h] at hb
    exact ⟨ratio_nonneg hl _, hb⟩
  · rename_i h
    refine ⟨le_rfl, zero_le_one, (le_div_iff₀ hl).mpr ?_⟩
    have hk : (k:ℝ) + 1 ≤ t := by exact_mod_cast Nat.lt_of_not_ge h
    nlinarith [sq_nonneg (l+1)]

end

end CliqueSubdivisions.Histogram
