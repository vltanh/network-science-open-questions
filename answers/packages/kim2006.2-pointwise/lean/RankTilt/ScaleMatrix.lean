module

public import RankTilt.TerminalScale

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

theorem pin_lower : 1 / (m:ℝ) ≤ pinFactor 200 m := (div_le_iff₀' h.mpos).mpr h.pin_ge

omit h in
theorem log_time_nonneg : 0 ≤ Real.log (m+1:ℝ) := Real.log_nonneg (by simp)

theorem load_cap (B t : ℕ) :
    0 ≤ loadCap m B t ∧
    loadCap m B t ≤ 4*B*t*pinFactor 200 m + 16*b := by
  have := h.pin_pos
  have := log_time_nonneg (m:=m)
  unfold loadCap
  exact ⟨by positivity,by linarith [h.logM]⟩

theorem load_abs (B t : ℕ) :
    0 ≤ absLoad m B t ∧
    absLoad m B t ≤ 5*B*t*pinFactor 200 m + 16*b := by
  obtain ⟨hp,hu⟩ := h.load_cap B t
  unfold absLoad
  refine ⟨by positivity,?_⟩
  have hh := mul_le_mul_of_nonneg_left h.pin_lower
    (show (0:ℝ) ≤ (B:ℝ)*t by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,hu]

theorem quad_numeric {B t : ℕ} {A C β E : ℝ} (ht : t ≤ m)
    (ha : A ∈ Set.Icc (0:ℝ) 4) (hc : C ∈ Set.Icc (0:ℝ) 4) (hb : 0 ≤ β)
    (h₁ : 1000000*β*b ≤ 1) (h₂ : 1000000*(β*t)*B*pinFactor 200 m ≤ 1)
    (h₃ : 4096*(β*t)^2*B ≤ E*m) :
    quadRegime A (C*B) (C*absLoad m B t) ((t:ℝ)/m) β ∧
    256*β^2*((t:ℝ)/m)^2*A*(C*B)*m ≤ E := by
  have hm := h.mpos
  have hh : β ≤ 1 := by nlinarith [h.bo]
  have hp : (t:ℝ)/m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hm).mpr (Nat.cast_le.mpr ht)⟩
  have hu : 1000000*β*((t:ℝ)/m)*B ≤ 1 := by
    have hx := mul_le_mul_of_nonneg_left h.pin_lower
      (show 0 ≤ 1000000*(β*t)*B by positivity)
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [hx,h₂]
  obtain ⟨hl,hl'⟩ := h.load_abs B t
  have ha' := ha.1
  have hc' := hc.1
  refine ⟨⟨mul_nonneg hc' hl,hp,?_,?_,?_⟩,?_⟩
  · rw [abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hc.2 hl' hl (by norm_num)) hb).trans ?_
    linarith only [h₁,h₂]
  · rw [abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg _)) (by positivity)).trans ?_
    linarith only [hu]
  · have hx := mul_le_mul (mul_le_mul_of_nonneg_right ha.2
      (Nat.cast_nonneg (α:=ℝ) B)) hc.2 hc' (by positivity)
    have ht' := mul_le_mul (pow_le_of_le_one hb hh (by decide : 2 ≠ 0))
      hx (by positivity) hb
    linarith only [hu,mul_le_mul_of_nonneg_right ht' hp.1]
  · rw [div_pow]
    field_simp
    have hx := mul_le_mul ha.2 hc.2 hc' (by norm_num)
    have hv := mul_le_mul_of_nonneg_right hx (show 0 ≤ (β*t)^2*B by positivity)
    linarith only [h₃,hv]

theorem quad_small {B t : ℕ} {A C β E : ℝ} (ht : t ≤ m) (hlo : b^10 ≤ t)
    (ha : A ∈ Set.Icc (0:ℝ) 4) (hc : C ∈ Set.Icc (0:ℝ) 4) (hb : 0 ≤ β)
    (hB : B ≤ 2*d*(d+1)) (hβ : β*t ≤ y^6) (hE : 1 ≤ E) :
    quadRegime A (C*B) (C*absLoad m B t) ((t:ℝ)/m) β ∧
    256*β^2*((t:ℝ)/m)^2*A*(C*B)*m ≤ E := by
  let D := (↑(2*d*(d+1)):ℝ)
  have hd : 0 < D := h.Dpos
  have hk := h.pin_pos
  have hl := h.bp
  have hy := h.yp
  have hu : (B:ℝ) ≤ D := Nat.cast_le.mpr hB
  have hn : 0 < (t:ℝ) := (pow_pos hl 10).trans_le hlo
  refine h.quad_numeric ht ha hc hb ?_ ?_ ?_
  · apply le_of_mul_le_mul_right _ hn
    calc
      _ = 1000000*(β*t)*b := by ring
      _ ≤ b*(y^6)*b := by gcongr; exact h.blarge
      _ ≤ b*b^6*b := by gcongr; exact h.yb
      _ = b^8 := by ring
      _ ≤ b^10 := pow_le_pow_right₀ h.bo (by decide)
      _ ≤ _ := by simpa using hlo
  · calc
      _ ≤ y*(y^6)*D*pinFactor 200 m := by gcongr; exact h.ylarge
      _ = D*pinFactor 200 m*y^7 := by ring
      _ ≤ _ := h.pin_power 7 (by decide)
  · calc
      _ ≤ y*(y^6)^2*D := by gcongr; linarith [h.ylarge]
      _ = D*y^13 := by ring
      _ ≤ (m:ℝ) := h.Dpower 13 (by decide)
      _ ≤ _ := le_mul_of_one_le_left h.mpos.le hE

theorem line_small {t : ℕ} {β E : ℝ} (ht : t ≤ m) (hlo : b^10 ≤ t)
    (hb : 0 ≤ β) (hβ : β*t ≤ y^6) (hE : 1 ≤ E) :
    quadRegime 1 (2*(↑(d-1):ℝ)) (absLoad m (2*(d-1)) t) ((t:ℝ)/m) β ∧
    256*β^2*((t:ℝ)/m)^2*1*(2*(↑(d-1):ℝ))*m ≤ E := by
  have hB : 2*(d-1) ≤ 2*d*(d+1) := by nlinarith [Nat.sub_le d 1]
  simpa only [Nat.cast_mul,Nat.cast_ofNat,one_mul] using
    h.quad_small ht hlo (A:=1) (C:=1) (by constructor <;> norm_num)
      (by constructor <;> norm_num) hb hB hβ hE

theorem outer_small {t : ℕ} {β E : ℝ} (ht : t ≤ m) (hlo : b^10 ≤ t)
    (hb : 0 ≤ β) (hβ : β*t ≤ y^6) (hE : 1 ≤ E) :
    let D := 2*d*(d+1)
    quadRegime 4 (4*D) (4*absLoad m D t) ((t:ℝ)/m) β ∧
    256*β^2*((t:ℝ)/m)^2*4*(4*D)*m ≤ E :=
  h.quad_small ht hlo (by constructor <;> norm_num)
    (by constructor <;> norm_num) hb le_rfl hβ hE

theorem early_time {r t : ℕ} {u : ℝ} (hr : k ≤ r) (ht : b^10 ≤ t)
    (hu : 1/y^2 ≤ 1-u) :
    0 ≤ timeScale m r t u ∧ timeScale m r t u * t ≤ y^3 := by
  have hy := h.yp
  have hh : harmonicTail m r ≤ y := by
    refine le_trans ?_ h.tail
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hr le_rfl)
      (fun _ _ _ => by positivity)
  have hs := harmonic_nonneg m r
  have hp : 0 < 1-u := lt_of_lt_of_le (by positivity) hu
  have ht₀ := (pow_pos h.bp 10).trans_le ht
  unfold timeScale
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht₀.le
  calc
    _ ≤ y := hh
    _ = y^3*(1/y^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

theorem outer_time {r t : ℕ} {u E : ℝ} (hr : k ≤ r) (ht : t ≤ m) (hlo : b^10 ≤ t)
    (hu : 1/y^2 ≤ 1-u) (hE : 1 ≤ E) :
    let β := 16*(timeScale m r t u * 4)
    let D := 2*d*(d+1)
    quadRegime 4 (4*D) (4*absLoad m D t) ((t:ℝ)/m) β ∧
    256*β^2*((t:ℝ)/m)^2*4*(4*D)*m ≤ E := by
  obtain ⟨hs,hv⟩ := h.early_time hr hlo hu
  refine h.outer_small ht hlo (by positivity) ?_ hE
  calc
    _ = 64*(timeScale m r t u * t) := by ring
    _ ≤ y*y^3 := mul_le_mul (by linarith [h.ylarge]) hv (by positivity) h.yp.le
    _ = y^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ h.yo (by decide)

end pointData

end RankTilt
