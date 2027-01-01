module

public import CliqueSubdivisions.BareShift

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Forest Pivot

variable {n : ℕ} {z y x δ η C : ℝ}

variable {S T : EdgeSet n}

def fits (z C : ℝ) (S : EdgeSet n) :=
  nearProfile (coreSize S) (coreSurplus S) n z (C / scale n z)

lemma fits_mono {K : ℝ} (hz : 0 < z) (hc : C ≤ K) (hf : fits z C S) : fits z K S := by
  have h := div_le_div_of_nonneg_right hc (show 0 ≤ scale n z from Real.sqrt_nonneg _)
  have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf
  exact ⟨h₁,h₂,h₃.trans h,h₄.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg z)),
    h₅.trans (mul_le_mul_of_nonneg_right hh (pow_nonneg hz.le 3))⟩

private lemma scale_error (h : Band n z) (hc : 0 ≤ C) (hl : z/2 ≤ x) (hu : x ≤ 2*z)
    (d : ℕ) :
    C / scale n x * n * x^d ≤ 4*C / scale n z * n * (2*z)^d := by
  have hs := h.scale_compare hl
  have h₁ : 0 < scale n x := by linarith only [hs,h.scale_pos]
  have h₂ := h.scale_pos
  have hh : C / scale n x ≤ 4*C / scale n z := by
    rw [div_le_div_iff₀ h₁ h₂]
    linarith only [mul_le_mul_of_nonneg_left hs hc]
  have hx := (half_pos h.pos).trans_le hl
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity))
    (pow_le_pow_left₀ hx.le hu d) (by positivity) (by positivity)

lemma move_profile (h : Band n z) (hc : 0 ≤ C) (hl : z/2 ≤ x) (hu : x ≤ 2*z)
    (hm : |x-z| ≤ stepSize n z) (hf : fits x C S) :
    |(coreSize S:ℝ)-meanSize n z| ≤ (32*C+4) / scale n z * n * z^2 ∧
    |(coreSurplus S:ℝ)-meanSurplus n z| ≤ (32*C+4) / scale n z * n * z^3 := by
  have hx := (half_pos h.pos).trans_le hl
  have hz := h.pos
  have hscale := h.scale_pos
  have h₁ := hf.2.2.2.1.trans (scale_error h hc hl hu 2)
  have h₂ := hf.2.2.2.2.trans (scale_error h hc hl hu 3)
  have hs := (size_move n hz hx hu).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have ht := (surplus_move n h.double hx hu).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  constructor
  · apply (abs_sub_le _ (meanSize n x) _).trans
    apply (add_le_add h₁ hs).trans
    calc
      _ = (16*C+2) / scale n z * n * z^2 := by unfold stepSize; ring
      _ ≤ _ := by
        gcongr <;> norm_num
  apply (abs_sub_le _ (meanSurplus n x) _).trans
  apply (add_le_add h₂ ht).trans
  exact le_of_eq (by unfold stepSize; ring)

def fromLeft (z C : ℝ) (S : EdgeSet n) := ∃ T ⊆ S, fits (lowerZ n z) C T

def fromRight (z C : ℝ) (S : EdgeSet n) := ∃ T, S ⊆ T ∧ fits (upperZ n z) C T

lemma fromLeft_mono (n : ℕ) (z C : ℝ) : Monotone (fromLeft (n := n) z C) := by
  rintro S T h ⟨U,hU,hf⟩
  exact ⟨U,hU.trans h,hf⟩

lemma fromRight_anti (n : ℕ) (z C : ℝ) : Antitone (fromRight (n := n) z C) := by
  rintro S T h ⟨U,hU,hf⟩
  exact ⟨U,h.trans hU,hf⟩

private lemma between {a b c d r : ℝ} (ha : |a-d| ≤ r) (hc : |c-d| ≤ r)
    (hab : a ≤ b) (hbc : b ≤ c) : |b-d| ≤ r :=
  abs_le.mpr ⟨(abs_le.mp ha).1.trans (sub_le_sub_right hab _),
    (sub_le_sub_right hbc _).trans (abs_le.mp hc).2⟩

lemma interpolate (h : Band n z) (hc : 0 ≤ C)
    (hs : (32*C+4)/scale n z ≤ 1/8)
    (hl : fromLeft z C S) (hu : fromRight z C S) : fits z (32*C+4) S := by
  obtain ⟨L,hL,hl⟩ := hl
  obtain ⟨U,hU,hu⟩ := hu
  have h₁ := move_profile h hc h.lower (h.lower_lt.le.trans
    (by linarith only [h.pos] : z ≤ 2*z)) (by
      rw [lowerZ,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos h.step_pos]) hl
  have h₂ := move_profile h hc (show z/2 ≤ upperZ n z by linarith only [h.lt_upper,h.pos]) h.upper
    (by rw [upperZ,add_sub_cancel_left,abs_of_pos h.step_pos]) hu
  have := h.scale_pos
  exact near_raw h.center (by positivity) hs
    (between h₁.1 h₂.1 (Nat.cast_le.mpr (size_mono hL)) (Nat.cast_le.mpr (size_mono hU)))
    (between h₁.2 h₂.2 (Nat.cast_le.mpr (surplus_mono hL)) (Nat.cast_le.mpr (surplus_mono hU)))

end

end CliqueSubdivisions.Bare
