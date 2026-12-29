module

public import RankTilt.VisitScale

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

open Filter Topology

variable {n d m k j q : ℕ} {s y b : ℝ}

namespace pointData

variable (h : pointData n d m k j s y b)

include h

theorem secant_scale :
    let g := secantCost (3*s) (1/s^2)
    0 ≤ g ∧ g ≤ 32*s^3 ∧ 3*s*(1/s^2)+g*(1/s^5+1/s^5) ≤ 4/s := by
  have hs := h.sp
  have hh : secantCost (3*s) (1/s^2) ≤ 32*s^3 := by
    rw [secantCost,one_div,div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right h.so (sq_nonneg s)]
  refine ⟨secant_nonneg (by linarith [h.so]) (by positivity),hh,?_⟩
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hh (by positivity)) _).trans ?_
  field_simp
  linarith [h.large]

theorem exposure_scale :
    let g := secantCost (3*s) (1/s^2)
    8*g*Real.exp (8*g)*pinFactor 200 m*↑(2*d*(d+1))*harmonicTail m k ≤ 1/s := by
  let g := secantCost (3*s) (1/s^2)
  let K := pinFactor 200 m
  let D := (↑(2*d*(d+1)):ℝ)
  have hs := h.sp
  have hk : 0 < K := h.pin_pos
  have hd : 0 < D := h.Dpos
  have hg : 0 ≤ g := h.secant_scale.1
  have hh : 8*g ≤ Real.exp (8*g) := by linarith [Real.add_one_le_exp (8*g)]
  have hu : D*K ≤ Real.exp (-(s^12)) := h.pin_decay
  have ht : 0 ≤ harmonicTail m k := harmonic_nonneg m k
  have hv : 16*g+s+s ≤ s^12 := by
    have hb : 1000*s^3 ≤ s^12 := by
      calc
        _ ≤ s*s^3 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
        _ = s^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ h.so (by decide)
    have he : s ≤ s^3 := by simpa using pow_le_pow_right₀ h.so (by decide : 1 ≤ 3)
    linarith only [hb,he,h.secant_scale.2.1,hs]
  calc
    _ = 8*g*Real.exp (8*g)*(D*K)*harmonicTail m k := by dsimp only [g,K,D]; ring
    _ ≤ Real.exp (8*g)*Real.exp (8*g)*Real.exp (-(s^12))*y := by
      gcongr
      exact h.tail
    _ ≤ Real.exp (-s) := by
      rw [←h.ratio,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      linarith only [hv]
    _ ≤ _ := by rw [Real.exp_neg,h.ratio,←one_div]; exact one_div_le_one_div_of_le hs h.sy

theorem loss_scale : -Real.log (1-1/s^2) ≤ 1/s := by
  have hs := h.sp
  have hx := (h.fraction_small 2 (by decide)).2
  have ha : 0 < 1-1/s^2 := by linarith
  rw [←Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr ha)).trans ?_
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ ha]
  field_simp
  nlinarith [h.large]

end pointData

/-- Exponential cost of the exterior comparison, including the harmonic interaction charge. -/
theorem moveScale {n d m k j q : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hq : q ∈ Ioc j (min (4*(2*d*(d+1))) m))
    (hi : innerProduct m q ≤ (4:ℝ)^q) :
    let W := moveCost m (2*d*(d+1)) k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2)
    0 < W ∧ Real.log W + q*Real.log m ≤ 3*s*k + q*(2*Real.log 2 + 10/s) := by
  let D := 2*d*(d+1)
  let V := visitCost m D (3*s) (1/s^5)
  have hs := h.sp
  have hm := h.mpos
  have hq' : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hq).1)
  have ht : 0 < 1-1/s^2 := by linarith [(h.fraction_small 2 (by decide)).2]
  have hp := innerProduct_pos m q
  have hv : 0 < V := zero_lt_one.trans_le (visitCost_one _ _ _ _)
  have hn : 0 < visitCost m (2*d*(d+1)) (3*s) (1/s^5) := hv
  have h₁ := Real.log_le_log hp hi
  rw [Real.log_pow,show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at h₁
  have h₂ : Real.log V ≤ q*(1/s) := by
    have hh : V ≤ 1+1/s := h.visit_bound
    nlinarith [Real.log_le_sub_one_of_pos hv,
      mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ 1/s)]
  have h₃ := mul_le_mul_of_nonneg_right h.secant_scale.2.2 (Nat.cast_nonneg (α:=ℝ) q)
  have h₄ := mul_le_mul_of_nonneg_right h.exposure_scale (Nat.cast_nonneg (α:=ℝ) q)
  have h₅ := mul_le_mul_of_nonneg_right h.loss_scale (Nat.cast_nonneg (α:=ℝ) q)
  dsimp only [moveCost]
  refine ⟨by positivity,?_⟩
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul hp.ne' hn.ne',Real.log_exp,Real.log_pow,Real.log_mul hm.ne' ht.ne']
  have h₆ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (show 0 ≤ 1/s by positivity)
  simp only [div_eq_mul_inv,V,D] at h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end RankTilt
