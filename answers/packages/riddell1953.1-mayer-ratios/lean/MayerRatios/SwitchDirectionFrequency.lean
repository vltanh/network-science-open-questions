module

public import MayerRatios.SwitchDirectionAxis

@[expose] public section

namespace MayerRatios.Switch.Direction

open Filter Topology
open scoped Classical
noncomputable section

variable {y b v : ℝ}

lemma sine (hy : 0 < y) : Real.sinc y * y = Real.sin y := by
  rw [Real.sinc_of_ne_zero hy.ne',div_mul_cancel₀ _ hy.ne']

lemma reference (hy : 0 < y) : (Real.sinc y*y)^2 + c y ^ 2 = 1 := by
  rw [sine hy,c,neg_sq,Real.sin_sq_add_cos_sq]

/-- The axis equations give the squared length of the sine and cosine components. -/
lemma magnitude (hre : (c y+Real.cos v)*(1+2*b*Real.cos v) = 0)
    (him : Real.sinc y*v = (1+2*b*(c y+Real.cos v))*Real.sin v) :
    (Real.sinc y*v)^2 + c y ^ 2 = (1+2*b*(c y+Real.cos v))^2 := by
  let r := 1+2*b*(c y+Real.cos v)
  have he : r*Real.cos v = -c y := by
    unfold r
    linarith only [hre]
  calc
    _ = (r*Real.sin v)^2 + (r*Real.cos v)^2 := by rw [him,he,neg_sq]
    _ = _ := by rw [mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]

lemma frequency (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hv : 0 ≤ v) (hvy : v ≠ y)
    (hre : (c y+Real.cos v)*(1+2*b*Real.cos v) = 0)
    (him : Real.sinc y*v = (1+2*b*(c y+Real.cos v))*Real.sin v) :
    0 < c y ∧ 0 < b ∧ Real.pi < v ∧ 1+2*b*Real.cos v = 0 ∧
      Real.sinc y*v = 2*b*c y*Real.sin v ∧ 0 < c y+Real.cos v ∧ Real.cos v < 0 := by
  let r := 1+2*b*(c y+Real.cos v)
  have ha : 0 < Real.sinc y := Real.sinc_pos (by rwa [abs_of_pos hy])
  have h₀ := reference hy
  have h₁ : (Real.sinc y*v)^2 + c y ^ 2 = r^2 := magnitude hre him
  have h₂ := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb.1
  have hl : y < v := by
    by_contra! h
    have hc : 0 ≤ c y+Real.cos v := by
      rw [c]
      linarith only [Real.cos_le_cos_of_nonneg_of_le_pi hv hp.le h]
    have hr : 1 ≤ r := le_add_of_nonneg_right (mul_nonneg h₂ hc)
    have hs := (sq_le_sq₀ zero_le_one (zero_le_one.trans hr)).mpr hr
    have ht := (sq_lt_sq₀ (mul_nonneg ha.le hv) (mul_pos ha hy).le).mpr
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne h hvy) ha)
    linarith only [ht,h₀,h₁,hs]
  have hr : 1 < r^2 := by
    have ht := (sq_lt_sq₀ (mul_pos ha hy).le (mul_nonneg ha.le hv)).mpr
      (mul_lt_mul_of_pos_left hl ha)
    linarith only [ht,h₀,h₁]
  have he : 1+2*b*Real.cos v = 0 := by
    apply (mul_eq_zero.mp hre).resolve_left
    intro h
    simp [r,h] at hr
  have hd : r = 2*b*c y := by unfold r; linarith only [he]
  have hr' : 1 < r := by
    have himp : 0 < r+1 := by rw [hd,add_comm]; exact hb.2
    exact sub_pos.mp (pos_of_mul_pos_right
      (show 0 < (r+1)*(r-1) by linarith only [hr]) himp.le)
  have hb' : 0 < b := lt_of_le_of_ne hb.1 fun h => by simp [← h] at he
  have hc : 0 < c y := pos_of_mul_pos_right (by rw [← hd]; exact zero_lt_one.trans hr') h₂
  have hn : Real.cos v < 0 :=
    lt_of_not_ge fun h => by linarith only [he,mul_nonneg h₂ h]
  have hs : 0 < c y+Real.cos v := by
    apply pos_of_mul_pos_right _ h₂
    unfold r at hr'
    linarith only [hr']
  have hv' : Real.pi < v := by
    by_contra! h
    rw [c] at hs
    linarith only [Real.cos_le_cos_of_nonneg_of_le_pi hy.le h hl.le,hs]
  exact ⟨hc,hb',hv',he,him.trans (congrArg (· * Real.sin v) hd),hs,hn⟩

end
end MayerRatios.Switch.Direction
