module

public import CliqueSubdivisions.GrowingScaleStep
public import CliqueSubdivisions.BareRegularMeans
public import CliqueSubdivisions.GrowingObserve

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Pivot Forest Bare

namespace ScaleGrid

variable {n : ℕ} {x z η θ ξ : ℝ}

lemma square (n : ℕ) (hx : 0 < x) (a : ℝ) :
    a * surplusScale n x / x = a * x^2 * n := by
  unfold surplusScale
  field_simp

lemma near_scale (hx : Small x) (hxe : x ≤ η/8) (he : η ≤ 1/1000)
    (hη : θ ≤ η) {S : EdgeSet n}
    (hp : nearProfile (coreSize S) (coreSurplus S) n x θ) : AtScale x (32*η) S := by
  obtain ⟨hl,hu,hl',hu'⟩ := regular_means n hx
  have hs := (raw_scales hx (by linarith only [hη,he]) hp).2.2.2
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hp.2.2.2.1
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hp.2.2.2.2
  have hpos := hx.pos
  have hx2 : 0 ≤ (n:ℝ)*x^2 := by positivity
  have hx3 : 0 ≤ (n:ℝ)*x^3 := by positivity
  unfold AtScale volume
  rw [square n hpos,square n hpos]
  push_cast
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hl,hs₁,Nat.cast_nonneg (α:=ℝ) (coreSurplus S),
      mul_le_mul_of_nonneg_right hxe hx2,mul_le_mul_of_nonneg_right hη hx2,
      mul_nonneg hp.2.2.1 hx2]
  · linarith only [hu,hs₂,hs,mul_le_mul_of_nonneg_right hxe hx2,
      mul_le_mul_of_nonneg_right hη hx2,mul_nonneg hp.2.2.1 hx2]
  · unfold surplusScale
    linarith only [hl',hu₁,mul_le_mul_of_nonneg_right hxe hx3,
      mul_le_mul_of_nonneg_right hη hx3,mul_nonneg hp.2.2.1 hx3]
  · unfold surplusScale
    linarith only [hu',hu₂,mul_le_mul_of_nonneg_right hxe hx3,
      mul_le_mul_of_nonneg_right hη hx3,mul_nonneg hp.2.2.1 hx3]

lemma scale_change (hz : 0 < z) (hxl : (1-3*η)*z ≤ x) (hxu : x ≤ (1+3*η)*z)
    (hp : 0 < η) (he : η ≤ 1/1000) (hb : 512*η ≤ ξ) {k : ℕ} (hk : k ≤ 3) :
    (1-ξ)*z^k ≤ (1-32*η)*x^k ∧ (1+32*η)*x^k ≤ (1+ξ)*z^k := by
  have hη : 0 ≤ 1 - 3*η := by linarith
  have ha : 0 ≤ 1 - 32*η := by linarith
  have hc : 1 - 9*η ≤ (1-3*η)^3 := by
    linarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 1-η by linarith only [he])]
  have hd : (1+3*η)^3 ≤ 1 + 21*η := by
    have h₁ : 1+3*η ≤ 2 := by linarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le]
  constructor
  · have ha' := hc.trans (pow_le_pow_of_le_one hη (by linarith) hk)
    have hl : 1-ξ ≤ (1-32*η)*(1-3*η)^k := by
      linarith only [mul_le_mul_of_nonneg_left ha' ha,hb,hp,sq_nonneg η]
    apply (mul_le_mul_of_nonneg_right hl (pow_nonneg hz.le k)).trans
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hη hz.le) hxl k) ha
  · have ha' := (pow_le_pow_right₀ (by linarith) hk).trans hd
    have hl : (1+32*η)*(1+3*η)^k ≤ 1+ξ := by
      linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1+32*η by positivity),
        hb,hp,mul_le_mul_of_nonneg_left he hp.le]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (pow_nonneg hz.le k))
    rw [mul_assoc (1+32*η) ((1+3*η)^k), ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((mul_nonneg hη hz.le).trans hxl) hxu k) (by positivity)

lemma adjacent (hz : 0 < z) (hxl : (1-3*η)*z ≤ x) (hxu : x ≤ (1+3*η)*z)
    (hp : 0 < η) (he : η ≤ 1/1000) (hb : 512*η ≤ ξ)
    {S : EdgeSet n} (h : AtScale x (32*η) S) : AtScale z ξ S := by
  have hx := lt_of_lt_of_le (mul_pos (show 0 < 1-3*η by linarith) hz) hxl
  have hn := Nat.cast_nonneg (α:=ℝ) n
  obtain ⟨hl,hu⟩ := scale_change hz hxl hxu hp he hb (show 2 ≤ 3 by decide)
  obtain ⟨hl',hu'⟩ := scale_change hz hxl hxu hp he hb (le_refl 3)
  unfold AtScale at *
  rw [square n hx,square n hx] at h
  rw [square n hz,square n hz]
  refine ⟨(mul_le_mul_of_nonneg_right hl hn).trans h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right hu hn),?_,?_⟩
  · unfold surplusScale at *
    linarith only [mul_le_mul_of_nonneg_right hl' hn,h.2.2.1]
  · unfold surplusScale at *
    linarith only [mul_le_mul_of_nonneg_right hu' hn,h.2.2.2]

end ScaleGrid

end CliqueSubdivisions.GrowingPivot.Bracket
