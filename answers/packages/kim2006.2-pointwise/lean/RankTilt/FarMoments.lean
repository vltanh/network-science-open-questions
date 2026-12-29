module

public import RankTilt.RootMoments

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

theorem load_tiny {t : ℕ} (ht : b^10 ≤ t) :
    loadCap m (2*d*(d+1)) t ≤ t := by
  have hh := (h.load_cap (2*d*(d+1)) t).2
  have hb : 32*b ≤ (t:ℝ) := by
    have hu : 32*b ≤ b^2 := by nlinarith [h.blarge]
    exact hu.trans ((pow_le_pow_right₀ h.bo (by decide : 2 ≤ 10)).trans ht)
  have hx : 8*(↑(2*d*(d+1)):ℝ)*pinFactor 200 m ≤ 1 := by
    have hd := h.Dpos
    have hk := h.pin_pos
    linarith only [h.pin_power 1 (by decide),mul_le_mul_of_nonneg_left
      (show 8 ≤ y by linarith [h.ylarge]) (mul_pos hd hk).le]
  linarith only [hh,hb,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) t)]

theorem far_residual {t : ℕ} (hlo : b^10 ≤ t) :
    let W := residualCoeff m (d-1) (2*d*(d+1)) t 0
    0 ≤ W ∧ W ≤ 4+9*t*((d:ℝ)/m) := by
  have hh := h.load_tiny hlo
  have hp := (h.load_cap (2*d*(d+1)) t).1
  have hm := h.mpos
  dsimp only [residualCoeff]
  rw [sub_zero,one_mul]
  exact ⟨by positivity,add_le_add_right (mul_le_mul (by linarith)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hm.le)
    (by positivity) (by positivity)) _⟩

theorem far_time {r t : ℕ} (hr : k ≤ r) (hlo : b^10 ≤ t) :
    let β := 2*(timeScale m r t 0 * residualCoeff m (d-1) (2*d*(d+1)) t 0)
    0 ≤ β ∧ β*t ≤ y^2 + y^2*t*((d:ℝ)/m) := by
  let W := residualCoeff m (d-1) (2*d*(d+1)) t 0
  obtain ⟨hp,hu⟩ := h.far_residual hlo
  have hy := h.yp
  have hw := harmonic_nonneg m r
  have ht := (pow_pos h.bp 10).trans_le hlo
  have hh : harmonicTail m r ≤ y := by
    refine le_trans ?_ h.tail
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hr le_rfl) (fun _ _ _ => by positivity)
  dsimp only [timeScale]
  rw [sub_zero,one_mul]
  refine ⟨by positivity,?_⟩
  calc
    _ = 2*harmonicTail m r * W := by unfold W; field_simp
    _ ≤ 2*y*(4+9*t*((d:ℝ)/m)) := mul_le_mul
      (mul_le_mul_of_nonneg_left hh (by norm_num)) hu hp (by positivity)
    _ ≤ _ := by
      have hx : 18*y ≤ y^2 := by nlinarith [h.ylarge]
      linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ t*((d:ℝ)/m) by positivity)]

theorem far_scale {t : ℕ} {β : ℝ} (ht : t ≤ m) (hlo : b^10 ≤ t)
    (hb : β*t ≤ y^2+y^2*t*((d:ℝ)/m)) :
    1000000*β*b ≤ 1 ∧ β*t ≤ y^2*(d+1:ℝ) := by
  have hn := h.npos
  have hy := h.yp
  have hp := h.bp
  have hm := h.mpos
  constructor
  · have h₁ : 4000000*y^2*b ≤ b^10 := by
      have hx : 4000000 ≤ b^2 := by nlinarith [h.blarge]
      calc
        _ ≤ b^2*b^2*b := mul_le_mul_of_nonneg_right
          (mul_le_mul hx (pow_le_pow_left₀ hy.le h.yb _) (by positivity) (by positivity)) hp.le
        _ = b^5 := by ring
        _ ≤ _ := pow_le_pow_right₀ h.bo (by decide)
    have h₂ : 2000000*y^2*b*(2/(n:ℝ)) ≤ 1 := by
      rw [←mul_div_assoc,div_le_one hn]
      have hx := h.n_power 10 (by decide)
      linarith [show 0 ≤ b^10 by positivity]
    have hx := h₁.trans hlo
    apply le_of_mul_le_mul_right _ ((pow_pos hp 10).trans_le hlo)
    rw [h.d_over_m] at hb
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right hb hp.le,hx,Nat.cast_nonneg (α:=ℝ) t]
  have hx : (t:ℝ)*(d/m:ℝ) ≤ d := by
    rw [←mul_div_assoc,div_le_iff₀ hm,mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left hx (sq_nonneg y)]

theorem far_bound {t : ℕ} {β : ℝ} (hb : 0 ≤ β) (hh : β*t ≤ y^2*(d+1:ℝ)) :
    1000000*(β*t)*↑(2*(d-1))*pinFactor 200 m ≤ 1 ∧
    4096*(β*t)^2*↑(2*(d-1)) ≤ (y^6*((d:ℝ)^2/n))*m := by
  have hn := h.npos
  have hy := h.yp
  have hd : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr h.positive
  have hp := h.pin_pos
  have hx : (↑(2*(d-1)):ℝ) ≤ 2*d := by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le d 1)
  constructor
  · calc
      _ ≤ y*(y^2*(d+1:ℝ))*(2*d)*pinFactor 200 m := by gcongr; exact h.ylarge
      _ = (↑(2*d*(d+1)):ℝ)*pinFactor 200 m*y^3 := by push_cast; ring
      _ ≤ _ := h.pin_power 3 (by decide)
  have hu : β*t ≤ y^2*(2*d) := hh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc
    _ ≤ 4096*(y^2*(2*d:ℝ))^2*(2*d) := by gcongr
    _ = 32768*y^4*(d:ℝ)^3 := by ring
    _ ≤ y^6*(d:ℝ)^3/2 := by
      have hx' : 65536 ≤ y^2 := by nlinarith [h.ylarge]
      linarith only [mul_le_mul_of_nonneg_right hx'
        (show 0 ≤ y^4*(d:ℝ)^3 by positivity)]
    _ = _ := by
      field_simp
      linarith only [h.eq]

theorem far_moment {r t : ℕ} (hr : k ≤ r)
    (ht : t ≤ m) (hlo : b^10 ≤ t) (hs : n ≤ d^2) :
    momentRegime m (d-1) (2*d*(d+1)) t
      (timeScale m r t 0 * residualCoeff m (d-1) (2*d*(d+1)) t (0*0))
      (timeScale m r t 0 * 4) (y^6*((d:ℝ)^2/n)) := by
  have hn := h.npos
  have hu : 1/y^2 ≤ 1-0 := by rw [sub_zero]; exact div_le_self zero_le_one (one_le_pow₀ h.yo)
  have he : 1 ≤ y^6*((d:ℝ)^2/n) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.yo)
    ((one_le_div hn).mpr (by exact_mod_cast hs))
  obtain ⟨h₁,h₂⟩ := h.outer_time hr ht hlo hu he
  obtain ⟨hp,hv⟩ := h.far_time hr hlo
  obtain ⟨hx,hw⟩ := h.far_scale ht hlo hv
  obtain ⟨hy,hz⟩ := h.far_bound hp hw
  have hq := h.quad_numeric (A:=1) (C:=1) ht (by constructor <;> norm_num)
    (by constructor <;> norm_num) hp hx hy hz
  simp only [Nat.cast_mul,Nat.cast_ofNat,one_mul] at hq
  rw [zero_mul]
  exact ⟨hq.1,h₁,hq.2,h₂⟩

theorem far_regime (hd : 2 ≤ d) (hs : n ≤ d^2) :
    smoothRegime m (d-1) (2*d*(d+1)) k (max k ⌈b^10⌉₊) 0 0 0 (y^6*((d:ℝ)^2/n)) := by
  have hh := (h.excluded_log (r:=0) (by
    rw [Nat.cast_zero]
    exact pow_nonneg h.yp.le _)).1
  refine ⟨le_max_left _ _,max_lt h.cut_lt h.r_tail,h.degree_cap,Or.inr ⟨rfl,rfl⟩,
    ⟨le_rfl,zero_lt_one⟩,⟨le_rfl,by norm_num⟩,by norm_num,hh,h.pair_zero hd,
    h.sparsity,?_⟩
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp ht
  exact h.far_moment (le_max_left k ⌈b^10⌉₊) ht₂
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht₁.le))) hs

theorem rho_bound : 0 ≤ (d:ℝ)/(n-1:ℝ) ∧
    (d:ℝ)/(n-1:ℝ) ≤ 1 ∧ (d:ℝ)/(n-1:ℝ) ≤ 2*((d:ℝ)/n) := by
  have hn := h.npos
  have hd := h.dpos
  have h₁ : (d:ℝ)+1 ≤ n := by exact_mod_cast h.nd
  have h₂ : 2 ≤ (n:ℝ) := by
    have : 2 ≤ n := by have := h.dp; have := h.nd; omega
    exact_mod_cast this
  have hp : 0 < (n:ℝ)-1 := by linarith
  refine ⟨div_nonneg hd.le hp.le,(div_le_one hp).mpr (by linarith),?_⟩
  rw [←mul_div_assoc,div_le_div_iff₀ hp hn]
  nlinarith

theorem far_grid :
    gridError n d m + 36*((d:ℝ)/(n-1:ℝ))*harmonicTail m 0 ≤
      200+236*b+20*((d:ℝ)^2/n) := by
  obtain ⟨hp,hρ,hx⟩ := h.rho_bound
  have hh := mul_le_mul hρ h.harmonics (harmonic_nonneg _ _) zero_le_one
  have hv := (pow_le_of_le_one hp hρ (by decide : 2 ≠ 0)).trans hx
  have he := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) d)
  dsimp only [gridError]
  rw [show (d:ℝ)^2/n=d*((d:ℝ)/n) by ring]
  linarith only [hh,he,hρ]

theorem rough_short :
    4*(↑(max k ⌈b^10⌉₊ - k):ℝ) + 200+236*b+(b+3)+1 ≤ b^20 := by
  have ht : max k ⌈b^10⌉₊ - k ≤ ⌈b^10⌉₊ := by omega
  have hh := (Nat.cast_le.mpr ht).trans (Nat.ceil_lt_add_one (pow_nonneg h.bp.le 10)).le
  have hw : b ≤ b^10 := by simpa using pow_le_pow_right₀ h.bo (by decide : 1 ≤ 10)
  have hu := pow_le_pow_right₀ h.bo (by decide : 11 ≤ 20)
  linarith [h.blarge,mul_le_mul_of_nonneg_right h.blarge (show 0 ≤ b^10 by positivity)]

theorem width_gain :
    20*((d:ℝ)^2/n)+y^6*((d:ℝ)^2/n) ≤ y^8*((d:ℝ)^2/n) := by
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht := mul_le_mul_of_nonneg_right h.ylarge (show 0 ≤ y^6 by positivity)
  linarith [one_le_pow₀ h.yo (n:=6),pow_le_pow_right₀ h.yo (by decide : 7 ≤ 8)]

end pointData

/-- An upper correction small compared with the large-degree extremal rate. -/
theorem smoothFar {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b)
    (hd : 2 ≤ d) (hs : n ≤ d^2) :
    ∃ (r : ℕ) (E : ℝ), smoothRegime m (d-1) (2*d*(d+1)) k r 0 0 0 E ∧
      -(d:ℝ)^2/(12*n) + gridError n d m +
        smoothCorrection m (d-1) (2*d*(d+1)) k r 0 ((d:ℝ)/(n-1:ℝ)) 0 0 E ≤
      b^20 + y^8*((d:ℝ)^2/n) := by
  refine ⟨max k ⌈b^10⌉₊,y^6*((d:ℝ)^2/n),h.far_regime hd hs,?_⟩
  have he := (h.excluded_log (r:=0) (by rw [Nat.cast_zero]; exact pow_nonneg h.yp.le _)).2
  have hx : 1/s ≤ 1 := (div_le_one h.sp).mpr h.so
  have hy : -(d:ℝ)^2/(12*n) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simp only [smoothCorrection,Nat.sub_zero,sub_zero,one_mul,zero_mul,add_zero]
  linarith only [he,hx,hy,h.far_grid,h.log_term,h.rough_short,h.width_gain]

end RankTilt
