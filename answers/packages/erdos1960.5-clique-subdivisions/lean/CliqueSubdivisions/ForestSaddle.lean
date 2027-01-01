module

public import CliqueSubdivisions.ForestParameter

/-! Choice of the forest parameter gives a quadratic loss in the central
range of internal edge counts, and a uniform exponential loss outside it. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {z d x a : ℝ}

def defect (z a : ℝ) := a + parameter z * exp (-a) - parameter z

def center (z x : ℝ) := x+(z-x)/32

def rootMean (z x : ℝ) := parameter z * exp (-center z x)

lemma defect_above (hz : Small z) (ha : z ≤ a) (ha' : a ≤ 3) :
    z*(a-z)/3+(a-z)^2/16 ≤ defect z a := by
  have hd : 0 ≤ a-z := sub_nonneg.mpr ha
  have hh := expo_negative hd (show a-z ≤ 3 by linarith only [hz.pos,ha'])
  have he : defect z a =
      (1-parameter z * exp (-z))*(a-z) + parameter z * exp (-z)*expo (-(a-z)) := by
    unfold defect expo
    rw [show -a = -z + -(a-z) by ring,exp_add]
    linarith only [parameter_eq hz.pos]
  rw [he]
  have hl := mul_le_mul hz.mu.1 hh (show 0 ≤ (a-z)^2/8 by positivity)
    (by linarith only [hz.mu.1])
  linarith only [hl,mul_le_mul_of_nonneg_right hz.mu.2 hd]

lemma defect_below (hz : Small z) (ha : z/2 ≤ a) (ha' : a ≤ z) :
    defect z a ≤ -z*(z-a)/5 := by
  have hd : 0 ≤ z-a := sub_nonneg.mpr ha'
  have hh : expo (z-a) ≤ 11*(z-a)^2/20 := by
    have he := expo_small hd (by linarith only [ha,hz.small])
    linarith only [he,mul_le_mul_of_nonneg_right (show z-a ≤ 1/10 by
      linarith only [ha,hz.small]) (sq_nonneg (z-a)),sq_nonneg (z-a)]
  have he : defect z a = -(1-parameter z * exp (-z))*(z-a) +
      parameter z * exp (-z)*expo (z-a) := by
    unfold defect expo
    rw [show -a = -z + (z-a) by ring,exp_add]
    linarith only [parameter_eq hz.pos]
  rw [he]
  have hu := mul_le_mul hz.mu.2 hh (expo_nonneg hd) (by linarith only [hz.small])
  have hh' : parameter z * exp (-z) ≤ 1-499*z/1000 := by
    rw [parameter_eq hz.pos]
    linarith only [hz.upper]
  linarith only [hu,mul_le_mul_of_nonneg_right hh' hd,
    mul_le_mul_of_nonneg_right (show z-a ≤ z/2 by linarith only [ha]) hd,
    mul_nonneg hz.pos.le (sq_nonneg (z-a)),mul_nonneg hz.pos.le hd]

lemma action_identity (hz : Small z) (a x : ℝ) :
    action (parameter z) x (parameter z * exp (-a)) 0 =
      parameter z * expo (x-a) - (x-a + defect z a)^2/2 := by
  have hc := parameter_pos hz.pos
  have hl : log (parameter z / (parameter z * exp (-a))) = a := by
    rw [show parameter z / (parameter z * exp (-a)) = exp a by
      rw [exp_neg]; field_simp,log_exp]
  unfold action
  rw [hl,tilt]
  simp only [mul_zero,exp_zero,mul_one,one_mul,defect,expo]
  rw [sub_eq_add_neg x a,exp_add]
  ring

lemma defect_product (hz : Small z) (hx : 49*z/100 ≤ x) (hx' : x ≤ 3) :
    2*z*(x-center z x)^2 + 2*|x-center z x|^3 ≤
      (x-center z x)*defect z (center z x) := by
  by_cases h : z ≤ x
  · have ha : z ≤ center z x := by unfold center; linarith only [h]
    have hb : center z x ≤ 3 := by unfold center; linarith only [h,hx']
    have hd : 0 ≤ x-center z x := by unfold center; linarith only [h]
    have he := mul_le_mul_of_nonneg_left (defect_above hz ha hb) hd
    rw [abs_of_nonneg hd]
    have hp := mul_nonneg hz.pos.le (sq_nonneg (x-center z x))
    have hp' := pow_nonneg hd 3
    generalize defect z (center z x) = d at he ⊢
    unfold center at *
    linarith only [he,hp,hp']
  have ha : z/2 ≤ center z x := by unfold center; linarith only [hx,hz.pos]
  have hb : center z x ≤ z := by unfold center; linarith only [h]
  have hd : x-center z x ≤ 0 := by unfold center; linarith only [h]
  have he := mul_le_mul_of_nonpos_left (defect_below hz ha hb) hd
  rw [abs_of_nonpos hd]
  have hp := mul_nonneg hz.pos.le (sq_nonneg (x-center z x))
  have hp' := mul_le_mul_of_nonneg_right
    (show -(x-center z x) ≤ z by unfold center;linarith only [hx,hz.pos])
    (sq_nonneg (x-center z x))
  generalize defect z (center z x) = d at he ⊢
  unfold center at *
  linarith only [he,hp,hp']

lemma action_near (hz : Small z) (hx : 49*z/100 ≤ x) (hx' : x ≤ 3) :
    action (parameter z) x (rootMean z x) 0 ≤ -(z*(x-z)^2/1024) := by
  rw [rootMean,action_identity hz]
  let d := x-center z x
  have hd : |d| ≤ 1 := by
    unfold d center
    exact abs_le.mpr ⟨by linarith only [hz.pos,hz.small,hx],by linarith only [hz.pos,hx']⟩
  have ht := mul_le_mul_of_nonneg_left (expo_cubic hd) (parameter_pos hz.pos).le
  have hp := mul_le_mul_of_nonneg_right hz.upper (sq_nonneg d)
  have hq := mul_le_mul_of_nonneg_right hz.two (show 0 ≤ |d|^3 by positivity)
  have hs := defect_product hz hx hx'
  rw [show z*(x-z)^2/1024 = z*d^2 by unfold d center;ring]
  linarith only [ht,hp,hq,hs,sq_nonneg (defect z (center z x)),
    show 0 ≤ |d|^3 by positivity, mul_nonneg hz.pos.le (sq_nonneg d)]

lemma root_pos (hz : Small z) (x : ℝ) : 0 < rootMean z x :=
  mul_pos (parameter_pos hz.pos) (exp_pos _)

lemma root_upper (hz : Small z) (hx : 49*z/100 ≤ x) : rootMean z x ≤ 1 := by
  rw [rootMean,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  refine le_trans ?_ (add_one_le_exp _)
  unfold center
  linarith only [hz.upper,hx,hz.pos]

lemma root_near (hz : Small z) (hx : x ≤ 5*z/4) : 1-rootMean z x ≤ 2*z := by
  have hl : 1-center z x ≤ rootMean z x :=
    (one_sub_le_exp_neg _).trans (le_mul_of_one_le_left (exp_pos _).le hz.one)
  unfold center at hl
  linarith only [hl,hx,hz.pos]

lemma action_low (hz : Small z) (hx : 0 ≤ x) (hx' : x ≤ 49*z/100) :
    action (parameter z) x 1 0 ≤ -(z^3/2000) := by
  let b := parameter z-1
  have hb : z/2 ≤ b := by unfold b;linarith only [hz.lower]
  have hb' : b ≤ 1/1000 := by unfold b; linarith only [hz.upper,hz.small]
  have hb₀ : 0 ≤ b := by linarith only [hz.pos,hb]
  have hl := mul_le_mul_of_nonneg_left (log_upper hb₀) (show 0 ≤ 1+b by positivity)
  have he := expo_small hx (show x ≤ 1/10000 by linarith only [hz.small,hx'])
  rw [action,show parameter z = 1+b by unfold b;ring,div_one,tilt]
  simp only [mul_zero,exp_zero,mul_one,one_mul]
  linarith only [hl,he,pow_le_pow_left₀ hx hx' 3,
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ b^3 by positivity),
    pow_le_pow_left₀ (show 0 ≤ z/2 by linarith only [hz.pos]) hb 3,
    pow_nonneg hz.pos.le 3]

lemma action_high (hz : Small z) (hx : 3 ≤ x) :
    action (parameter z) x (parameter z * exp (-x)) 0 ≤ -(z^3/2000) := by
  rw [action_identity hz,sub_self,zero_add,show expo 0 = 0 by simp [expo],mul_zero,zero_sub]
  have hl : 1 ≤ defect z x := by
    unfold defect
    linarith only [hx,hz.two,
      mul_pos (parameter_pos hz.pos) (exp_pos (-x))]
  linarith only [pow_le_pow_left₀ (by norm_num) hl 2,
    pow_le_pow_left₀ hz.pos.le hz.small 3]

/-- The saddle coordinate x lies within a quarter of z. -/
def Central (z x : ℝ) := 3*z/4 ≤ x ∧ x ≤ 5*z/4

lemma remote_saddle (hz : Small z) (hx : 0 ≤ x) (hn : ¬ Central z x) :
    ∃ y, 0 < y ∧ y ≤ 1 ∧ action (parameter z) x y 0 ≤ -(z^3/16384) := by
  by_cases hl : x ≤ 49*z/100
  · exact ⟨1,zero_lt_one,le_rfl,by
      linarith only [action_low hz hx hl,pow_nonneg hz.pos.le 3]⟩
  by_cases hu : x ≤ 3
  · have h : z/4 ≤ |x-z| := by
      by_contra! he
      obtain ⟨h₁,h₂⟩ := abs_lt.mp he
      exact hn ⟨by linarith only [h₁],by linarith only [h₂]⟩
    have hs := pow_le_pow_left₀ (show 0 ≤ z/4 by linarith only [hz.pos]) h 2
    rw [sq_abs] at hs
    exact ⟨rootMean z x,root_pos hz x,root_upper hz (not_le.mp hl).le,by
      linarith only [action_near hz (not_le.mp hl).le hu,mul_le_mul_of_nonneg_left hs hz.pos.le]⟩
  have hy : parameter z * exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [hz.two,add_one_le_exp x,hu]
  exact ⟨_,mul_pos (parameter_pos hz.pos) (exp_pos _),hy,by
    linarith only [action_high hz (not_le.mp hu).le,pow_nonneg hz.pos.le 3]⟩

end

end CliqueSubdivisions.Forest
