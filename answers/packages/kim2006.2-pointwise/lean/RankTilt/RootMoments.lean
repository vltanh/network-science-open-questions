module

public import RankTilt.SmoothScales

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

theorem clipped_load {t : ℕ} (ht : t ≤ m) (hs : (d:ℝ)^2/n ≤ s) :
    loadCap m (2*d*(d+1)) t * ((↑(d-1):ℝ)/m) ≤ 32*y^2+32 := by
  let D := (↑(2*d*(d+1)):ℝ)
  let K := pinFactor 200 m
  have hn := h.npos
  have hp := h.yp
  have hk : 0 < K := h.pin_pos
  have hd : 0 < D := h.Dpos
  have hw : t*K ≤ y :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hk.le).trans h.pin_le
  have hu : loadCap m (2*d*(d+1)) t ≤ 16*(d:ℝ)^2*y+16*b := by
    refine (h.load_cap _ _).2.trans ?_
    have hh : D ≤ 4*(d:ℝ)^2 := h.Dsize
    have h₁ := mul_le_mul hh hw (by positivity) (by positivity)
    linarith only [h₁]
  have hr : (↑(d-1):ℝ)/m ≤ 2/(n:ℝ) := by
    rw [←h.d_over_m]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) h.mpos.le
  have hb := h.bp
  refine (mul_le_mul hu hr (by positivity) (by positivity)).trans ?_
  have hc : (d:ℝ)^2 ≤ y*n := (div_le_iff₀ hn).mp (hs.trans h.sy)
  have ht' : b ≤ (n:ℝ) := by linarith [h.n_power 1 (by decide)]
  rw [←mul_div_assoc,div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right hc hp.le,ht']

theorem clipped_residual {t : ℕ} (ht : t ≤ m) (hs : (d:ℝ)^2/n ≤ s) :
    let W := residualCoeff m (d-1) (2*d*(d+1)) t 1
    0 ≤ W ∧ 2*W ≤ y^3 := by
  have hh := h.clipped_load ht hs
  have hp := (h.load_cap (2*d*(d+1)) t).1
  dsimp only [residualCoeff]
  rw [sub_self,zero_mul,add_zero]
  refine ⟨by positivity,?_⟩
  linarith [mul_le_mul_of_nonneg_right h.ylarge (sq_nonneg y),one_le_pow₀ h.yo (n:=2)]

theorem root_moment {r t : ℕ} {u c : ℝ} (hr : k ≤ r)
    (ht : t ≤ m) (hlo : b^10 ≤ t) (hs : (d:ℝ)^2/n ≤ s) (hu : 1/y^2 ≤ 1-u)
    (hc : u*c=1) :
    momentRegime m (d-1) (2*d*(d+1)) t
      (timeScale m r t u * residualCoeff m (d-1) (2*d*(d+1)) t (u*c))
      (timeScale m r t u * 4) 1 := by
  rw [hc]
  obtain ⟨h₁,h₂⟩ := h.outer_time hr ht hlo hu (E:=1) le_rfl
  have hx := h.clipped_residual ht hs
  obtain ⟨hw,hv⟩ := h.early_time hr hlo hu
  let W := residualCoeff m (d-1) (2*d*(d+1)) t 1
  have hz : 0 ≤ W := hx.1
  have he : 2*(timeScale m r t u * W)*t ≤ y^6 := by
    calc
      _ = (timeScale m r t u * t)*(2*W) := by ring
      _ ≤ y^3*y^3 := mul_le_mul hv hx.2 (by positivity) (pow_nonneg h.yp.le _)
      _ = _ := by ring
  obtain ⟨h₃,h₄⟩ := h.line_small ht hlo (by positivity) he (E:=1) le_rfl
  exact ⟨h₃,h₁,h₄,h₂⟩

theorem mixing :
    let u := 1-1/y^2
    0 < u ∧ u < 1 ∧ 0 < 1/u ∧ 1/u ≤ 2 ∧ 1/u ≤ 1+2/y^2 ∧ u*(1/u)=1 := by
  have hy := h.yp
  have hh : 1/y^2 ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [h.ylarge]))
  have hu : 0 < 1-1/y^2 := by linarith
  refine ⟨hu,sub_lt_self _ (by positivity),one_div_pos.mpr hu,(div_le_iff₀ hu).mpr (by linarith),
    ?_,mul_one_div_cancel hu.ne'⟩
  rw [div_le_iff₀ hu]
  field_simp
  nlinarith [h.ylarge]

theorem root_regime (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s) :
    let r := ⌈b^10⌉₊
    let u := 1-1/y^2
    smoothRegime m (d-1) (2*d*(d+1)) 0 r r (1/u) u 1 := by
  obtain ⟨hp,hu,hc,hc',_,he⟩ := h.mixing
  have hk := h.small_cut hs
  have hh := h.sparsity
  rw [hk] at hh
  refine ⟨Nat.zero_le _,h.r_tail,h.degree_cap,Or.inl rfl,⟨hp.le,hu⟩,⟨hc.le,hc'⟩,he.le,
    (h.excluded_log (h.r_root hs)).1,h.pair_root hd hk ⟨hc.le,hc'⟩,hh,?_⟩
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp ht
  exact h.root_moment (hk ▸ Nat.zero_le _)
    ht₂ ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht₁.le)) hs (by rw [sub_sub_cancel]) he

theorem log_term : Real.log (4*(m+1:ℝ)) ≤ b+3 := by
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [h.logM,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem leading_cap :
    ((↑(d-1):ℝ)^3/m)*(1-1/(m:ℝ)^2)/24 ≤ (d:ℝ)^2/(12*n) := by
  have hn := h.npos
  have hm := h.mpos
  calc
    _ ≤ ((↑(d-1):ℝ)^3/m)/24 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (by positivity))) (by norm_num)
    _ ≤ ((d:ℝ)^3/m)/24 := by gcongr; exact Nat.sub_le _ _
    _ = _ := by
      field_simp
      linarith [congrArg (fun x : ℝ => (d:ℝ)^2*x) h.eq]

theorem grid_correction (hd : 2 ≤ d) :
    let P := ((↑(d-1):ℝ)^2/m)*pairBudget m (d-1)
    0 ≤ P ∧
    36*((d:ℝ)/(n-1:ℝ))*harmonicTail m 0 ≤ gridError n d m ∧
    0 ≤ gridError n d m ∧
    gridError n d m+44*P ≤ bulkError n d m := by
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr h.np
  have hp : 0 ≤ (d:ℝ)/(n-1:ℝ) := div_nonneg (by positivity) (by linarith)
  have hu := harmonic_nonneg m 0
  have hv := pairCorrectionBound n d m hd h.half h.shape
  have hh : (d:ℝ)^2/(12*n) + gridError n d m ≤ pairCorrection m (d-1)+bulkError n d m := by
    dsimp only [gridError]
    rw [←add_assoc]
    exact hv
  unfold pairCorrection at hh
  refine ⟨?_,?_,?_,?_⟩
  · unfold pairBudget pairVariance pairNoise
    positivity
  · unfold gridError
    dsimp only
    linarith [mul_nonneg hp hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg ((d:ℝ)/(n-1:ℝ)))]
  · unfold gridError
    positivity
  · linarith only [hh,h.leading_cap,show 0 ≤ ((↑(d-1):ℝ)^2/m) by positivity]

theorem leading_loss (hs : (d:ℝ)^2/n ≤ s) :
    let u := 1-1/y^2
    u*((1/u)^2*((↑(d-1):ℝ)^3/m)*(1-1/(m:ℝ)^2)/24) ≤ (d:ℝ)^2/(12*n)+1/s := by
  let u := 1-1/y^2
  let B := (d:ℝ)^2/(12*n)
  let A := ((↑(d-1):ℝ)^3/m)*(1-1/(m:ℝ)^2)/24
  obtain ⟨_,_,hc,_,hc',hu⟩ := h.mixing
  have h₁ : A ≤ B := h.leading_cap
  have h₂ : B ≤ s/12 := by
    unfold B
    rw [show (d:ℝ)^2/(12*n)=(d:ℝ)^2/n/12 by ring]
    gcongr
  have hp := h.sp
  have hy := h.yp
  have hb : 0 ≤ B := by unfold B; positivity
  have hf : u*(1/u)^2 = 1/u := by rw [sq,←mul_assoc,show u*(1/u)=1 from hu,one_mul]
  calc
    _ = u*(1/u)^2*A := by unfold A u; ring
    _ = 1/u*A := by rw [hf]
    _ ≤ 1/u*B := mul_le_mul_of_nonneg_left h₁ hc.le
    _ ≤ (1+2/y^2)*B := mul_le_mul_of_nonneg_right hc' hb
    _ = B+(2/y^2)*B := by ring
    _ ≤ B+(2/y^2)*(s/12) := by gcongr
    _ ≤ _ := by
      apply add_le_add_right
      field_simp
      nlinarith [h.sy]

theorem mix_loss (hs : (d:ℝ)^2/n ≤ s) :
    (1-(1-1/y^2))*(Real.log (4*(m+1:ℝ))+1) ≤ 5/s := by
  have hp := h.sp
  have hy := h.yp
  rw [sub_sub_cancel]
  calc
    _ ≤ (1/y^2)*(5*y) := mul_le_mul_of_nonneg_left (by
      linarith [h.small_width hs,h.log_term,h.ylarge]) (by positivity)
    _ ≤ _ := by field_simp; linarith [h.sy]

end pointData

/-- Cancellation of the leading smooth correction through the square-root degree scale. -/
theorem smoothRoot {n d m j : ℕ} {s y b : ℝ} (h : pointData n d m 0 j s y b)
    (hd : 2 ≤ d) (hs : (d:ℝ)^2/n ≤ s) :
    ∃ (r : ℕ) (c u : ℝ), smoothRegime m (d-1) (2*d*(d+1)) 0 r r c u 1 ∧
      -(d:ℝ)^2/(12*n) + gridError n d m +
        smoothCorrection m (d-1) (2*d*(d+1)) 0 r r ((d:ℝ)/(n-1:ℝ)) c u 1 ≤
      10*bulkError n d m + 10/s := by
  refine ⟨⌈b^10⌉₊,1/(1-1/y^2),1-1/y^2,h.root_regime hd hs,?_⟩
  obtain ⟨hp,hg,hg',hb⟩ := h.grid_correction hd
  have h₁ := h.leading_loss hs
  have h₂ := h.mix_loss hs
  have h₃ := (h.excluded_log (h.r_root hs)).2
  have h₄ := mul_le_mul_of_nonneg_right h.mixing.2.1.le hp
  have h₅ : 0 ≤ 1/s := by have := h.sp; positivity
  simp only [smoothCorrection,Nat.sub_zero,Nat.sub_self,Nat.cast_zero,mul_zero,add_zero]
  rw [neg_div,show (10:ℝ)/s = 2*(5/s) by ring]
  have he : (5:ℝ)/s = 5*(1/s) := by ring
  rw [he] at h₂ ⊢
  linarith only [hp,hg,hg',hb,h₁,h₂,h₃,h₄,h₅]

end RankTilt
