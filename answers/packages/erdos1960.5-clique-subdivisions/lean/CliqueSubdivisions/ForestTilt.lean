module

public import CliqueSubdivisions.ForestSaddle

/-! The derivatives of the marked degree series bound the effect of
tilting the surplus by a small real parameter. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {z x t u v h : ℝ}

/-- Derivative of the surplus-marked degree sum at zero. -/
def gradient (r : ℝ) := r*(exp r-1) - 2*expo r

def gradient' (r : ℝ) := r*(exp r-1) - expo r

def slopeTilt (x t : ℝ) := exp (-2*t) * gradient (x*exp t)

def curveTilt (x t : ℝ) :=
  exp (-2*t) * ((x*exp t)*gradient' (x*exp t) - 2*gradient (x*exp t))

lemma expo_deriv (r : ℝ) : HasDerivAt expo (exp r - 1) r :=
  ((hasDerivAt_exp r).sub_const 1).fun_sub (hasDerivAt_id' r)

lemma gradient_deriv (r : ℝ) : HasDerivAt gradient (gradient' r) r := by
  have h := ((hasDerivAt_id' r).fun_mul ((hasDerivAt_exp r).sub_const 1)).fun_sub
    ((expo_deriv r).const_mul 2)
  convert h using 1
  · rfl
  unfold gradient' expo
  ring

lemma tilt_deriv (x t : ℝ) : HasDerivAt (tilt x) (slopeTilt x t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-2)).exp.fun_mul
    ((expo_deriv (x*exp t)).comp t ((hasDerivAt_exp t).const_mul x))
  convert h using 1
  · rfl
  simp only [slopeTilt,gradient,Function.comp_apply]
  ring

lemma slopeTilt_deriv (x t : ℝ) : HasDerivAt (slopeTilt x) (curveTilt x t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-2)).exp.fun_mul
    ((gradient_deriv (x*exp t)).comp t ((hasDerivAt_exp t).const_mul x))
  convert h using 1
  · rfl
  simp only [curveTilt,Function.comp_apply]
  ring

lemma lipschitz {f g : ℝ → ℝ} {a b C : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc a b, |g x| ≤ C) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    |f u - f v| ≤ C*|u-v| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C) (f := f) (f' := g) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hg t ht) hv hu

lemma grad_bound (hx : 0 ≤ x) (hx' : x ≤ 1) : |gradient' x| ≤ 2*x^2 := by
  have hh : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have hl := abs_le.mp (abs_exp_sub_one_sub_id_le hh)
  have hu := (abs_le.mp (abs_exp_sub_one_le hh)).2
  rw [abs_of_nonneg hx] at hu
  have he := expo_nonneg hx
  unfold gradient' expo at *
  apply abs_le.mpr
  constructor
  · linarith only [hl.2,mul_le_mul_of_nonneg_left (one_le_exp hx) hx,sq_nonneg x]
  linarith only [he,mul_le_mul_of_nonneg_left hu hx]

lemma grad_size (hx : 0 ≤ x) (hx' : x ≤ 1) : |gradient x| ≤ 2*x^3 := by
  have h := lipschitz gradient_deriv (a := 0) (b := x) (C := 2*x^2)
    (fun u hu => (grad_bound hu.1 (hu.2.trans hx')).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.1 hu.2 _) (by norm_num))) ⟨hx,le_rfl⟩ ⟨le_rfl,hx⟩
  rw [show gradient 0 = 0 by simp [gradient,expo],sub_zero,sub_zero,abs_of_nonneg hx] at h
  exact h.trans_eq (by ring)

lemma curve_bound (hz : Small z) (hx : Central z x) (ht : |t| ≤ 1) :
    |curveTilt x t| ≤ 4096*z^3 := by
  let r := x*exp t
  have hx' : 0 ≤ x := by linarith only [hz.pos,hx.1]
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 4*z := by
    unfold r
    linarith only [hz.pos,hx.2,mul_le_mul_of_nonneg_left (exp_box ht).2 hx']
  have hr'' : r ≤ 1 := by linarith only [hr',hz.small]
  have he : exp (-2*t) ≤ 9 := by
    rw [show (-2:ℝ)*t = (↑(2:ℕ))*(-t) by push_cast;ring,exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (exp_box (show |-t| ≤ 1 by rwa [abs_neg])).2 2).trans_eq
      (by norm_num)
  have hh : |r * gradient' r - 2 * gradient r| ≤ 6*r^3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul 2,abs_of_nonneg hr,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left (grad_bound hr hr'') hr,grad_size hr hr'']
  rw [curveTilt,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul he hh (abs_nonneg _) (by norm_num)).trans
    (by linarith only [pow_le_pow_left₀ hr hr' 3,pow_nonneg hz.pos.le 3])

lemma tilt_remainder (hz : Small z) (hx : Central z x) (hh : |h| ≤ 1) :
    |tilt x h - tilt x 0 - h*gradient x| ≤ 4096*z^3*h^2 := by
  let I := Set.Icc (-|h|) |h|
  have h₀ : 0 ∈ I := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have h₁ : h ∈ I := abs_le.mp le_rfl
  have hd (t : ℝ) (ht : t ∈ I) : |slopeTilt x t - gradient x| ≤ 4096*z^3*|h| := by
    have hm := lipschitz (slopeTilt_deriv x)
      (fun _ hu => curve_bound hz hx ((abs_le.mpr hu).trans hh)) ht h₀
    rw [show slopeTilt x 0 = gradient x by simp [slopeTilt],sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht)
      (mul_nonneg (by norm_num) (pow_nonneg hz.pos.le _)))
  have he (t : ℝ) : HasDerivAt (fun u => tilt x u-u*gradient x)
      (slopeTilt x t-gradient x) t := by
    simpa only [one_mul] using
      (tilt_deriv x t).fun_sub ((hasDerivAt_id' t).mul_const (gradient x))
  have hm := lipschitz he hd h₁ h₀
  rw [zero_mul,sub_zero,sub_zero,show tilt x h-h*gradient x-tilt x 0 =
    tilt x h-tilt x 0-h*gradient x by ring,mul_assoc _ |h|,← sq,sq_abs] at hm
  exact hm

lemma central_lower (hz : Small z) (hx : Central z x) : 49*z/100 ≤ x := by
  linarith only [hx.1,hz.pos]

lemma root_difference (hz : Small z) (hx : Central z x) :
    |rootMean z x - parameter z * exp (-z)| ≤ 2*|x-z| := by
  have ha : |z-center z x| ≤ |x-z| := by
    rw [show z-center z x = 31/32 * -(x-z) by unfold center;ring,
      abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<31/32)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
  have hh : |z-center z x| ≤ 1 := ha.trans (abs_le.mpr
    ⟨by linarith only [hx.1,hz.small], by linarith only [hx.2,hz.small]⟩)
  have he : rootMean z x - parameter z * exp (-z) =
      parameter z * exp (-z) * (exp (z-center z x) - 1) := by
    rw [rootMean,show -center z x = -z+(z-center z x) by ring,exp_add]
    ring
  rw [he,abs_mul,abs_of_pos (mul_pos (parameter_pos hz.pos) (exp_pos _))]
  have hp : parameter z * exp (-z) ≤ 1 := by linarith only [hz.mu.2,hz.pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans
    ((abs_exp_sub_one_le hh).trans (mul_le_mul_of_nonneg_left ha (by norm_num)))

lemma grad_difference (hz : Small z) (hx : Central z x) :
    |rootMean z x * gradient x - parameter z * exp (-z) * gradient z| ≤
      12*z^2*|x-z| := by
  have h₀ : 0 ≤ x := by linarith only [hz.pos,hx.1]
  have hh : |gradient x-gradient z| ≤ 8*z^2*|x-z| := by
    apply lipschitz gradient_deriv (a := 0) (b := 2*z) _
      ⟨h₀,by linarith only [hz.pos,hx.2]⟩ ⟨hz.pos.le,by linarith only [hz.pos]⟩
    intro u hu
    exact (grad_bound hu.1 (by linarith only [hu.2,hz.small])).trans
      (by linarith only [pow_le_pow_left₀ hu.1 hu.2 2])
  have he : 0 ≤ 2*|x-z| := by positivity
  have h₁ := mul_le_mul (root_difference hz hx)
    (grad_size hz.pos.le (by linarith only [hz.small])) (abs_nonneg _) he
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (gradient x-gradient z))
    (root_upper hz (central_lower hz hx))).trans hh
  rw [show rootMean z x * gradient x - parameter z * exp (-z) * gradient z =
    rootMean z x * (gradient x-gradient z) + (rootMean z x-parameter z*exp (-z))*gradient z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (rootMean z x-parameter z*exp (-z)),abs_of_pos (root_pos hz x)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (show z ≤ 1 by linarith only [hz.small])
    (show 0 ≤ z^2*|x-z| by positivity)]

lemma centered_action (hz : Small z) (hx : Central z x) (hh : |h| ≤ 1) :
    action (parameter z) x (rootMean z x) h -
      h*(parameter z*exp (-z)*gradient z) ≤
      -(z*(x-z)^2/2048)+100000*z^3*h^2 := by
  have h₀ := action_near hz (central_lower hz hx) (by linarith only [hx.2,hz.small])
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _)
    (root_upper hz (central_lower hz hx))).trans (tilt_remainder hz hx hh)
  have h₁' := (mul_le_mul_of_nonneg_left (le_abs_self _) (root_pos hz x).le).trans h₁
  have h₂ := mul_le_mul_of_nonneg_left (grad_difference hz hx) (abs_nonneg h)
  rw [← abs_mul] at h₂
  have hs := mul_nonneg hz.pos.le (sq_nonneg (|x-z| - 12288*z*|h|))
  rw [sub_sq,sq_abs,mul_pow _ |h|,sq_abs] at hs
  rw [action] at h₀ ⊢
  linarith only [h₀,h₁',(le_abs_self _).trans h₂,hs,
    mul_nonneg (pow_nonneg hz.pos.le 3) (sq_nonneg h)]

end

end CliqueSubdivisions.Forest
