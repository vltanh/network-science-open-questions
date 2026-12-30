module

public import MayerRatios.SoftSlope

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

open Complex
variable {L R : ℝ} {w : ℂ}

def point (L : ℝ) (w : ℂ) := ((L:ℂ) + w)/3

def track (L : ℝ) := point L '' arc

def start (L : ℝ) := (L+2)/3

def upperEnd (L : ℝ) := point L (vertical (-2) Real.pi)

def lowerEnd (L : ℝ) := point L (vertical (-2) (5*Real.pi/6))

lemma descend_mem (L : ℝ) (y : ℝ) (hy : y ∈ Set.Icc (5*Real.pi/6) Real.pi) :
    point L (vertical (-2) y) ∈ track L := ⟨_,Or.inr ⟨y,hy,rfl⟩,rfl⟩

lemma upper_mem (L : ℝ) : upperEnd L ∈ track L :=
  descend_mem L _ ⟨by linarith [Real.pi_pos],le_rfl⟩

lemma lower_mem (L : ℝ) : lowerEnd L ∈ track L :=
  descend_mem L _ ⟨le_rfl,by linarith [Real.pi_pos]⟩

lemma start_mem (L : ℝ) : ↑(start L) ∈ track L := by
  refine ⟨2,arc_start,?_⟩
  unfold point start
  push_cast
  rfl

lemma compact (L : ℝ) : IsCompact (track L) := by
  have hv (x : ℝ) : Continuous (vertical x) := by unfold vertical; fun_prop
  have hh : Continuous horizontal := by unfold horizontal vertical; fun_prop
  have h : IsCompact arc :=
    ((isCompact_Icc.image (hv _)).union (isCompact_Icc.image hh)).union (isCompact_Icc.image (hv _))
  exact h.image (show Continuous (point L) by unfold point; fun_prop)

lemma connected (L : ℝ) : IsPreconnected (track L) :=
  arc_connected.image _ (show Continuous (point L) by unfold point; fun_prop).continuousOn

lemma exact_tilt (L : ℝ) (w : ℂ) :
    tilt L w = (L:ℂ) * exp (2*L) / (L+w) * factor (opening L) (point L w) := by
  have h₁ : -3*point L w = -(L+w) := by unfold point; ring
  have h₂ : -6*point L w = -2*(L+w) := by unfold point; ring
  have h₃ : -(opening L:ℂ)*point L w = -(opening L:ℂ)/3*(L+w) := by unfold point; ring
  rw [factor,h₁,h₂,h₃,tilt]

lemma activity_of_ne (hL : 2 < L) (hx : (L:ℂ)+w ≠ 0)
    (hn : tilt L w ≠ 0) :
    factor (opening L) (point L w) ≠ 0 ∧
    change (opening L) (point L w) = inverseActivity L w := by
  rw [exact_tilt] at hn
  have h := right_ne_zero_of_mul hn
  have hl : (L:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  refine ⟨h,?_⟩
  rw [change,inverseActivity,exact_tilt]
  change ((L:ℂ)+w)/3 / _ = _
  field_simp

lemma exact_activity (hL : 2 < L) (hw : w ∈ arc)
    (hn : tilt L w ≠ 0) :
    factor (opening L) (point L w) ≠ 0 ∧
    change (opening L) (point L w) = inverseActivity L w :=
  activity_of_ne hL (arc_shift hL hw) hn

lemma endpoints (hL : 2 < L)
    (hs : ∀ w ∈ arc, (tilt L w).im < 0 ∨ 0 < (tilt L w).re)
    (ht : (tilt L (vertical (-2) Real.pi)).im < 0)
    (hb : 0 < (tilt L (vertical (-2) (5*Real.pi/6))).im) :
    (∀ z ∈ track L, factor (opening L) z ≠ 0 ∧ change (opening L) z ∈ domain) ∧
    0 < (change (opening L) (upperEnd L)).im ∧
    (change (opening L) (lowerEnd L)).im < 0 := by
  have hu : vertical (-2) Real.pi ∈ arc :=
    .inr ⟨_,⟨by linarith [Real.pi_pos],le_rfl⟩,rfl⟩
  have hd : vertical (-2) (5*Real.pi/6) ∈ arc :=
    .inr ⟨_,⟨le_rfl,by linarith [Real.pi_pos]⟩,rfl⟩
  have hp := pos_scale hL
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨hn,he⟩ := exact_activity hL hw (tilt_ne (hs _ hw))
    exact ⟨hn,he.symm ▸ in_domain hL (hs _ hw)⟩
  · have hn := tilt_ne (hs _ hu)
    rw [upperEnd,(exact_activity hL hu hn).2,inverse_scale]
    simp only [div_im,ofReal_re,ofReal_im,zero_mul,zero_div,zero_sub,← neg_div]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hp ht)) (normSq_pos.mpr hn)
  have hn := tilt_ne (hs _ hd)
  rw [lowerEnd,(exact_activity hL hd hn).2,inverse_scale]
  simp only [div_im,ofReal_re,ofReal_im,zero_mul,zero_div,zero_sub,← neg_div]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp hb)) (normSq_pos.mpr hn)

end
end MayerRatios.Soft
