module

public import RankTilt.ScaleLimit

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

theorem m_power (p : ℕ) (hp : p ≤ 99) : 1000000*b^p ≤ (m:ℝ) := by
  calc
    _ ≤ b*b^p := mul_le_mul_of_nonneg_right h.blarge (pow_nonneg h.bp.le p)
    _ = b^(p+1) := (pow_succ' _ _).symm
    _ ≤ b^100 := pow_le_pow_right₀ h.bo (by omega)
    _ ≤ _ := h.horizon

theorem n_power (p : ℕ) (hp : p ≤ 99) : 1000000*b^p ≤ (n:ℝ) := by
  calc
    _ ≤ b*b^p := mul_le_mul_of_nonneg_right h.blarge (pow_nonneg h.bp.le p)
    _ = b^(p+1) := (pow_succ' _ _).symm
    _ ≤ b^100 := pow_le_pow_right₀ h.bo (by omega)
    _ ≤ _ := h.vertices

theorem exp_factor : 16*Real.exp 16 ≤ y := by
  rw [←h.ratio]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith [h.large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem sparsity : sparse m k (2*d*(d+1)) := by
  let D := (↑(2*d*(d+1)):ℝ)
  let A := harmonicTail m k
  have hd : 0 < D := h.Dpos
  have ha : 0 ≤ A := harmonic_nonneg _ _
  have hp := h.pin_pos
  have hy := h.yp
  refine ⟨?_,?_,?_⟩
  · have ht := h.Dpower 0 (by decide)
    rw [pow_zero,mul_one] at ht
    exact Nat.cast_le (α:=ℝ) |>.mp ht
  · calc
      16*D*A ≤ y*D*y := by gcongr; linarith [h.ylarge]; exact h.tail
      _ = D*y^2 := by ring
      _ ≤ _ := h.Dpower 2 (by decide)
  · calc
      16*Real.exp 16*D*A*pinFactor 200 m ≤ y*D*y*pinFactor 200 m := by
        gcongr
        · exact h.exp_factor
        exact h.tail
      _ = D*pinFactor 200 m*y^2 := by ring
      _ ≤ _ := h.pin_power 2 (by decide)

theorem fraction_small (p : ℕ) (hp : 1 ≤ p) : 1/s^p ∈ Set.Ioc (0:ℝ) (1/2) := by
  have := h.sp
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have he := pow_le_pow_right₀ h.so hp
  rw [pow_one] at he
  linarith [h.large]

theorem choice (hq : q ≤ 4*(2*d*(d+1))) :
    2*q*(1/s^5) + 2*↑(2*d*(d+1))*harmonicTail m k ≤ (m:ℝ)*(1/s^2)*(1/s^5) := by
  have hs := h.sp
  have hy := h.yp
  have hq' : (q:ℝ) ≤ 4*(↑(2*d*(d+1)):ℝ) := by exact_mod_cast hq
  let D := (↑(2*d*(d+1)):ℝ)
  have hd : 0 < D := h.Dpos
  have hu : (harmonicTail m k)*s^7 ≤ y^8 := by
    have := harmonic_nonneg m k
    calc
      _ ≤ y*y^7 := by gcongr; exact h.tail; exact h.sy
      _ = _ := by ring
  have hx : s^2 ≤ y^8 :=
    (pow_le_pow_right₀ h.so (by decide : 2 ≤ 8)).trans (pow_le_pow_left₀ hs.le h.sy _)
  have hv : 10*D*y^8 ≤ m := by
    refine le_trans ?_ (h.Dpower 9 (by decide))
    rw [show 10*D*y^8 = D*y^8*10 by ring,show y^9 = y^8*y by ring,←mul_assoc (↑(2*d*(d+1)):ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [h.ylarge]) (by positivity)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu hd.le,hv,
    mul_le_mul_of_nonneg_right hq' (sq_nonneg s),mul_le_mul_of_nonneg_left hx hd.le]

end pointData

/-- The prescribed-rank and displacement conditions for the chosen logarithmic scales. -/
theorem terminalScales {n d m k j : ℕ} {s y b : ℝ} (h : pointData n d m k j s y b) :
    let D := 2*d*(d+1)
    j ≤ m ∧ sparse m k D ∧
      ∀ q ∈ Ioc j (min (4*D) m),
        moveRegime m D k q (3*s) (1/s^5) (1/s^2) (1/s^5) (1/s^2) := by
  have hh := h.m_power 2 (by decide)
  have hj : j ≤ m := Nat.cast_le (α:=ℝ) |>.mp (by nlinarith [h.j2,h.bo])
  have ha := h.fraction_small 5 (by decide)
  have hg := h.fraction_small 2 (by decide)
  refine ⟨hj,h.sparsity,?_⟩
  intro q hq
  obtain ⟨hq₀,hq₁⟩ := mem_Ioc.mp hq
  obtain ⟨hq₂,hq₃⟩ := le_min_iff.mp hq₁
  exact ⟨Nat.zero_lt_of_lt hq₀,hq₃,h.sparsity,by linarith [h.so],ha,
    ⟨hg.1,by linarith [hg.2]⟩,ha.1,⟨hg.1.le,by linarith [hg.2]⟩,h.choice hq₂⟩

end RankTilt
