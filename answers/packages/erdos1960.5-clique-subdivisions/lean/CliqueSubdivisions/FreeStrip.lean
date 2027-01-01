module

public import CliqueSubdivisions.Free
public import CliqueSubdivisions.ForestScale

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity

variable {w x z : ℝ} {n m : ℕ}

lemma strip_nonneg (hw : 0 < w) (n m : ℕ) (h : ℝ) : 0 ≤ strip n m w h := by
  unfold strip
  apply sum_nonneg
  intro S _
  split
  · rw [tilted,independent_eq hw,normalizer]
    positivity
  exact le_rfl

lemma free_rooted (hn : 0 < n) (hw : 0 < w) (hu : n*w ≤ 2) (s b : ℕ) :
    rootedWeight s b w * arg w 1 ^ b / b.factorial * exp (-(s:ℝ)*1 - pure w 1) ≤
      4 / ((n:ℝ) ^ (2/3:ℝ)) := by
  rw [normalized_rooted hw,mul_right_comm,← exp_add,
    show (s:ℝ)*1 + (-(s:ℝ)*1 - pure w 1) = -pure w 1 by ring, mul_comm, sum_mul]
  calc
    _ ≤ ∑ t ∈ range (b+1), borel s t 1 * (4 / ((n:ℝ) ^ (2/3:ℝ))) := by
      apply sum_le_sum
      intro t _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (free_local_four hn hw hu _)
        (borel_nonneg zero_le_one _ _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (borel_sum zero_le_one s b)

lemma rate_edges (hw : 0 < w) (hx : 0 ≤ x) (hxx : x^2 = 2*m*w) :
    (m:ℝ) ≤ rate w x 1 0 := by
  rw [rate,one_div,← div_eq_inv_mul, le_div_iff₀ hw]
  exact le_trans (by linarith only [hxx]) (tilt_lower hx 0)

lemma atom_edges (s : ℕ) {l : ℝ} (hl : (m:ℝ) ≤ l) :
    poissonAtom l s ≤ 3 / √(m+1:ℝ) := by
  have hl₀ : 0 ≤ l := (Nat.cast_nonneg _).trans hl
  have hm : poissonAtom l s * √l ≤ 2 := by
    rcases hl₀.eq_or_lt with h|h
    · rw [← h, sqrt_zero,mul_zero]
      norm_num
    exact atom_upper h s
  have hu : √(m+1:ℝ) ≤ √l+1 := (sqrt_le_left (by positivity)).mpr (by
    linarith only [sq_sqrt hl₀, sqrt_nonneg l, hl])
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hu (Histogram.atom_nonneg hl₀ s))
  linarith only [hm,atom_one hl₀ s]

lemma free_strip_upper (hw : 0 < w) (hx : 0 ≤ x) (hxx : x^2 = 2*m*w)
    (hn : 0 < n) {c : ℝ} (hc : c = n*w) (hc' : c ≤ 2) :
    strip n m w 0 ≤ 18*exp 3*√n * exp (action c x 1 0 / w) *
      (3/√(m+1:ℝ) * (4 / ((n:ℝ) ^ (2/3:ℝ)))) := by
  refine (strip_sum hw hx hxx n 0).trans ?_
  have hq := common_nonneg n m hw x zero_lt_one 0
  let f s := renewal (2*m+1) s (2*m) (x*exp 0)
  let R := 3/√(m+1:ℝ) * (4 / ((n:ℝ) ^ (2/3:ℝ)))
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ ∑ s ∈ range (n+1), common n m w x 1 0 * f s * R := by
      apply sum_le_sum
      intro s hs
      rw [layerBound,weight_identity hw zero_lt_one (Nat.le_of_lt_succ (mem_range.mp hs)),
        mul_assoc _ (poissonAtom _ s) _]
      have hrate := rate_edges hw hx hxx
      have hp := Histogram.atom_nonneg ((Nat.cast_nonneg _).trans hrate) s
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hq (renewal_nonneg (by positivity) _ _ _))
      exact (mul_le_mul_of_nonneg_left (free_rooted hn hw (hc ▸ hc') s (n-s)) hp).trans
        (mul_le_mul_of_nonneg_right (atom_edges s hrate) (by positivity))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      apply mul_le_mul_of_nonneg_right _ hR
      exact (mul_le_of_le_one_right hq (renewal_sum (by positivity) _ _ _)).trans
        (common_upper hw zero_lt_one hn hc hc' hxx 0)

lemma low_strip (hn : 0 < n) (hw : 0 < w) (hz : Small z) (hc : parameter z = n*w)
    (hx : radius w m < 49*z/100) :
    strip n m w 0 ≤ (216 * exp 3 * √n / ((n:ℝ) ^ (2/3:ℝ)) * exp (-(n*z^3/4000))) *
      (1 / √(m+1:ℝ)) := by
  have h₁ : action (parameter z) (radius w m) 1 0 / w ≤ -(n*z^3/4000) := by
    rw [div_le_iff₀ hw]
    have hu := mul_le_mul_of_nonneg_right hz.two (pow_nonneg hz.pos.le 3)
    rw [hc] at hu
    have hx₀ : 0 ≤ radius w m := sqrt_nonneg _
    linarith only [action_low hz hx₀ hx.le,hu]
  refine (free_strip_upper hw (sqrt_nonneg _) (radius_sq hw m) hn hc hz.two).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) (by positivity)) (by positivity)).trans_eq ?_
  ring

end

end CliqueSubdivisions.Forest
