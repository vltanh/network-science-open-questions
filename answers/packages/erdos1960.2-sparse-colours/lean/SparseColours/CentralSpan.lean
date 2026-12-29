module

public import SparseColours.Endpoints

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ c δ u : ℝ}
open Real (sqrt exp)
variable {P : ℕ → ℝ}

open Filter Topology

lemma LocalBound.slope (h : LocalBound n μ c C δ P) (hn : 1 ≤ n) {i j : ℕ}
    {D : ℝ} (hD : D * sqrt n ≤ δ*n)
    (hi : |(i:ℝ)-μ| ≤ D * sqrt n) (hj : |(j:ℝ)-μ| ≤ D * sqrt n) :
    c * exp (-C*D^2) * |((j:ℝ)-i)/sqrt n| ≤ |P j-P i| ∧
      |P j-P i| ≤ C * |((j:ℝ)-i)/sqrt n| := by
  have hh {i j : ℕ} (hij : i ≤ j) (hi : |(i:ℝ)-μ| ≤ D * sqrt n) (hj : |(j:ℝ)-μ| ≤ D * sqrt n) :
      c * exp (-C*D^2) * |((j:ℝ)-i)/sqrt n| ≤ |P j-P i| ∧
      |P j-P i| ≤ C * |((j:ℝ)-i)/sqrt n| := by
    obtain ⟨hl,hu⟩ := local_span h hij hD
      (by linarith only [(abs_le.mp hi).1]) (by linarith only [(abs_le.mp hj).2])
    have hp : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij)
    have h₀ := h.pos
    have ht : 0 ≤ P j-P i := le_trans (by positivity) hl
    have ht' : 0 < (n:ℝ) := by positivity
    rw [abs_of_nonneg ht,abs_of_nonneg (div_nonneg hp (Real.sqrt_nonneg _))]
    rw [mul_pow,Real.sq_sqrt ht'.le,← mul_assoc, mul_div_cancel_right₀ _ ht'.ne'] at hl
    exact ⟨le_trans (le_of_eq (by ring)) hl,hu.trans_eq (by ring)⟩
  rcases le_total i j with hij|hij
  · exact hh hij hi hj
  · simpa only [abs_div,abs_sub_comm (j:ℝ) i,abs_sub_comm (P j) (P i)] using hh hij hj hi

def halfGap (u : ℝ) := min u (1-u)/2

lemma gap_pos (hu : 0 < u) (hu' : u < 1) : 0 < halfGap u :=
  half_pos (lt_min hu (sub_pos.mpr hu'))

def centralSize (C u : ℝ) := sqrt (C / halfGap u)

lemma tail_distance {x p : ℝ} (hu : 0 < u) (hu' : u < 1) (hC : 0 < C)
    (hp : halfGap u ≤ p) (hx : x^2 * p ≤ C*n) : x ≤ centralSize C u * sqrt n := by
  refine le_of_sq_le_sq ?_ (by unfold centralSize; positivity)
  have ht := gap_pos hu hu'
  rw [mul_pow,centralSize,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans hx

lemma central_position (hv : CrossLaw μ C n P) (hC : 0 < C)
    (hu : 0 < u) (hu' : u < 1)
    (hl : halfGap u ≤ P m) (hr : halfGap u ≤ 1-P m) :
    |(m:ℝ)-μ| ≤ centralSize C u * sqrt n := by
  have hp : 0 ≤ centralSize C u * sqrt n := by unfold centralSize; positivity
  rw [abs_le]
  rcases le_total (m:ℝ) μ with h|h
  · have he := tail_distance hu hu' hC hl (hv.below m h)
    constructor <;> linarith only [he,h,hp]
  · have he := tail_distance hu hu' hC hr (hv.above m h)
    constructor <;> linarith only [he,h,hp]

lemma quantile_position {k : ℕ} (hv : CrossLaw μ C n P) (hC : 0 < C)
    (hu : 0 < u) (hu' : u < 1) (hn : 1 ≤ n) (hk : 0 < k)
    (hl : u ≤ P k) (hr : P (k-1) < u) :
    |(k:ℝ)-μ| ≤ (centralSize C u + 1) * sqrt n ∧
    |((k-1:ℕ):ℝ)-μ| ≤ (centralSize C u + 1) * sqrt n := by
  have hp : 0 ≤ centralSize C u * sqrt n := by unfold centralSize; positivity
  have h₁ : μ-k ≤ centralSize C u * sqrt n := by
    rcases le_total μ (k:ℝ) with h|h
    · linarith
    exact tail_distance hu hu' hC (by unfold halfGap; linarith only [hu,min_le_left u (1-u),hl])
      (hv.below k h)
  have h₂ : ((k-1:ℕ):ℝ)-μ ≤ centralSize C u * sqrt n := by
    rcases le_total ((k-1:ℕ):ℝ) μ with h|h
    · linarith
    exact tail_distance hu hu' hC (by unfold halfGap; linarith only [hu',min_le_right u (1-u),hr])
      (hv.above (k-1) h)
  rw [Nat.cast_sub hk,Nat.cast_one] at h₂ ⊢
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h₁,h₂,sqrtn_one hn]

end SparseColours.Occ
