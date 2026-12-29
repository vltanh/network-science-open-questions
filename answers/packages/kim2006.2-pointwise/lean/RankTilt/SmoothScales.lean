module

public import RankTilt.ScaleMatrix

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

theorem d_over_m : (d:ℝ)/m = 2/(n:ℝ) := by
  rw [div_eq_div_iff h.mpos.ne' h.npos.ne',mul_comm (d:ℝ),h.eq]

theorem degree_cap : d-1 ≤ m := by
  have := h.positive
  have := h.half
  nlinarith [Nat.sub_le d 1,h.shape]

theorem r_tail : ⌈b^10⌉₊ < m := by
  have hu := h.m_power 10 (by decide)
  have hv := one_le_pow₀ h.bo (n:=10)
  have hh := Nat.ceil_lt_add_one (pow_nonneg h.bp.le 10)
  exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith)

theorem size_m : 20 ≤ m := by
  have hh := h.m_power 0 (by decide)
  rw [pow_zero,mul_one] at hh
  have hm : 20 ≤ (m:ℝ) := by linarith
  exact_mod_cast hm

theorem pair_zero (hd : 2 ≤ d) :
    pairRegime m (2*(d-1)) (0*((↑(d-1):ℝ)/m)) := by
  exact ⟨h.size_m,by omega,by simp,by simp⟩

theorem pair_root (hd : 2 ≤ d) (hk : k = 0) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 2) :
    pairRegime m (2*(d-1)) (c*((↑(d-1):ℝ)/m)) := by
  have hm := h.mpos
  have hy := h.yp
  have hh := h.tail
  rw [hk] at hh
  have hA := harmonic_nonneg m 0
  have hb : (↑(d-1):ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hc' := hc.1
  refine ⟨h.size_m,by omega,by positivity,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 100*(2*((d:ℝ)/m))*(2*(d:ℝ))*y := by gcongr; exact hc.2
    _ = 400*(d:ℝ)^2*y/m := by ring
    _ ≤ 1 := by
      rw [div_le_one hm]
      refine le_trans ?_ (h.Dpower 2 (by decide))
      have hx : (d:ℝ)^2 ≤ (↑(2*d*(d+1)):ℝ) := by push_cast; nlinarith
      rw [show 400*(d:ℝ)^2*y = (d:ℝ)^2*(400*y) by ring]
      exact mul_le_mul hx (by nlinarith [h.ylarge]) (by positivity) h.Dpos.le

theorem excluded {r : ℕ} (hr : (r:ℝ) ≤ y^21) :
    exceptional m (2*d*(d+1)) r ≤ 1/s^2 := by
  let D := (↑(2*d*(d+1)):ℝ)
  let K := pinFactor 200 m
  have hd : 0 < D := h.Dpos
  have hk : 0 < K := h.pin_pos
  have hp : m*K ≤ y := h.pin_le
  have hm := h.mpos
  have hs := h.sp
  have hy := h.yp
  have h₁ : 2*(m:ℝ)^2/(m+1:ℝ)^8 ≤ 1/y^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hx : 2*y^3 ≤ (m:ℝ) := by
      have hh := h.m_power 3 (by decide)
      linarith [pow_le_pow_left₀ hy.le h.yb 3,show 0 ≤ y^3 by positivity]
    calc
      _ = (m:ℝ)^2*(2*y^3) := by ring
      _ ≤ (m:ℝ)^2*m := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (m:ℝ)^3 := by ring
      _ ≤ (m+1:ℝ)^3 := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by simp) (by decide)
  have h₂ : m*D*(r*K)^2 ≤ 1/y^3 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = D*K*(m*K)*(r:ℝ)^2*y^3 := by ring
      _ ≤ D*K*y*(y^21)^2*y^3 := by gcongr
      _ = D*K*y^46 := by ring
      _ ≤ _ := h.pin_power 46 (by decide)
  refine (add_le_add h₁ h₂).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right h.ylarge (sq_nonneg y),
    pow_le_pow_left₀ hs.le h.sy 2,sq_nonneg y]

theorem excluded_log {r : ℕ} (hr : (r:ℝ) ≤ y^21) :
    exceptional m (2*d*(d+1)) r < 1 ∧
    -Real.log (1-exceptional m (2*d*(d+1)) r) ≤ 1/s := by
  have hx := (h.fraction_small 2 (by decide)).2
  have hh := h.excluded hr
  refine ⟨by linarith,le_trans ?_ h.loss_scale⟩
  exact neg_le_neg (Real.log_le_log (by linarith) (by linarith))

theorem r_root (hs : (d:ℝ)^2/n ≤ s) : (↑⌈b^10⌉₊:ℝ) ≤ y^21 := by
  have hh := h.small_width hs
  have hu : b ≤ y^2 := by nlinarith [h.ylarge]
  have hr := Nat.ceil_lt_add_one (pow_nonneg h.bp.le 10)
  have hv := pow_le_pow_left₀ h.bp.le hu 10
  rw [←pow_mul,show 2*10=20 by decide] at hv
  have hw := mul_le_mul_of_nonneg_right h.ylarge (show 0 ≤ y^20 by positivity)
  linarith [one_le_pow₀ h.yo (n:=20)]

end pointData

end RankTilt
