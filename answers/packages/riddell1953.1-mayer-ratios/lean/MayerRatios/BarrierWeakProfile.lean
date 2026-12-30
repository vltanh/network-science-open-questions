module

public import MayerRatios.BarrierWeakStrip

@[expose] public section

namespace MayerRatios.Barrier.Weak

open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

variable {h p x y : ℝ} {z s t : ℂ}

/-- The squared modulus after factoring out the common exponential. -/
def profile (h p q y : ℝ) := p^2 + q^2 + 2*p*q*Real.cos (h*y)

private lemma factor (h p : ℝ) (s : ℂ) :
    B h p s = Complex.exp (-s) * ((p:ℂ) + ((1-p:ℝ):ℂ)*Complex.exp (-(h:ℂ)*s)) := by
  rw [B,show -(1+(h:ℂ))*s = -s + -(h:ℂ)*s by ring,Complex.exp_add]
  push_cast
  ring

private lemma modulus (h p : ℝ) (s : ℂ) :
    Complex.normSq (B h p s) =
      Real.exp (-s.re)^2 * profile h p (second h p s.re) |s.im| := by
  rw [factor,Complex.normSq_mul,Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp,Complex.neg_re,Complex.normSq_add,Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (Complex.exp _),Complex.norm_exp,
    Complex.normSq_ofReal,Complex.normSq_ofReal]
  have hc : Real.cos (h*|s.im|) = Real.cos (h*s.im) := by
    rcases le_total 0 s.im with hi|hi
    · rw [abs_of_nonneg hi]
    rw [abs_of_nonpos hi,mul_neg,Real.cos_neg]
  rw [profile,hc,second]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.neg_re,Complex.neg_im,Complex.exp_re,
    zero_mul,sub_zero,add_zero,neg_mul,Real.cos_neg]
  ring

def scale (z : ℂ) (x : ℝ) := Complex.normSq z * Real.exp (-x)^2

lemma root_profile (he : H h p z s = 0) :
    s.re^2 + |s.im|^2 = scale z s.re * profile h p (second h p s.re) |s.im| := by
  have h := congrArg Complex.normSq (sub_eq_zero.mp he)
  rw [Complex.normSq_mul,modulus,Complex.normSq_apply s] at h
  rw [scale,mul_assoc,← h,sq_abs,sq,sq]

lemma conjugate_impossible (hz : 0 < z.im) (he : H h p z s = 0)
    (ht : H h p z (conj s) = 0) (hi : 0 < s.im) : False := by
  have hconj : conj (B h p s) = B h p (conj s) := by
    simp [B,← Complex.exp_conj]
  have hr := congrArg (fun w : ℂ => conj w) (sub_eq_zero.mp he)
  rw [map_mul,hconj] at hr
  have hn : B h p (conj s) ≠ 0 := by
    intro hn
    have h := sub_eq_zero.mp ht
    rw [hn,mul_zero] at h
    exact hi.ne' (by simpa using congrArg Complex.im h)
  have hz' := mul_right_cancel₀ hn (hr.symm.trans (sub_eq_zero.mp ht))
  have him := congrArg Complex.im hz'
  rw [Complex.conj_im] at him
  linarith

variable {v q K : ℝ}

private lemma profile_anti (hh : 0 < h) (hw : h ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    AntitoneOn (profile h p q) (Set.Icc 0 Real.pi) := by
  intro y hy v hv hle
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg hh.le hy.1)
    ((mul_le_of_le_one_left hv.1 hw).trans hv.2)
    (mul_le_mul_of_nonneg_left hle hh.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcos (by positivity))

lemma in_strip (hh : 0 < h) (hw : h ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hy : y ∈ Set.Icc 0 Real.pi) (hv : v ∈ Set.Icc 0 Real.pi)
    (hs : x^2 + y^2 = K * profile h p q y)
    (ht : x^2 + v^2 = K * profile h p q v) : v = y := by
  have h := profile_anti hh hw hp hq
  rcases lt_trichotomy v y with he|he|he
  · have ht' := mul_le_mul_of_nonneg_left (h hv hy he.le) hK
    rw [← hs,← ht,add_le_add_iff_left] at ht'
    exact (((sq_lt_sq₀ hv.1 hy.1).mpr he).not_ge ht').elim
  · exact he
  have ht' := mul_le_mul_of_nonneg_left (h hy hv he.le) hK
  rw [← hs,← ht,add_le_add_iff_left] at ht'
  exact (((sq_lt_sq₀ hy.1 hv.1).mpr he).not_ge ht').elim

private lemma profile_lower (hp : 3/4 < p) (hq : 0 ≤ q) (h₁ : q ≤ 1/4) (y : ℝ) :
    1/4 ≤ profile h p q y := by
  have hcos := Real.neg_one_le_cos (h*y)
  have hpos : 0 < p := by linarith
  calc
    _ ≤ (p-q)^2 := by nlinarith
    _ ≤ _ := by
      unfold profile
      linarith only [mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*p*q by positivity)]

private lemma profile_diff (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (v y : ℝ) :
    profile h p q v - profile h p q y ≤ 4*q := by
  have ht : 0 ≤ 2*p*q := by positivity
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (h*v)) ht,
    mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (h*y)) ht,
    mul_le_mul_of_nonneg_right hp' hq]

lemma outside (hp : Small h p) (hK : 0 ≤ K) (hx : -1 < x)
    (hy : 0 < y) (hπ : y < Real.pi) (hv : Real.pi < v)
    (hgap : 1 ≤ (Real.pi^2-y^2)*(1+max x 0))
    (hs : x^2 + y^2 = K * profile h p (second h p x) y)
    (ht : x^2 + v^2 = K * profile h p (second h p x) v) : False := by
  have hq : 0 ≤ second h p x := mul_nonneg (sub_nonneg.mpr hp.upper) (Real.exp_pos _).le
  have hl : K ≤ 4*(x^2+Real.pi^2) := by
    have he := mul_le_mul_of_nonneg_left
      (profile_lower (h := h) hp.lower hq (hp.bound x hx) y) hK
    rw [← hs] at he
    linarith only [he,(sq_lt_sq₀ hy.le Real.pi_pos.le).mpr hπ]
  have hu : v^2 - y^2 ≤ 16*second h p x*(x^2 + Real.pi^2) := by
    have hp₀ : 0 ≤ p := by linarith [hp.lower]
    have he := mul_le_mul_of_nonneg_left
      (profile_diff (h := h) hp₀ hp.upper hq v y) hK
    rw [mul_sub,← ht,← hs] at he
    linarith only [he,mul_le_mul_of_nonneg_right hl hq]
  have hle := (sub_le_sub_right ((sq_lt_sq₀ Real.pi_pos.le (Real.pi_pos.trans hv).le).mpr hv).le
    (y^2)).trans hu
  have hm := mul_le_mul_of_nonneg_right hle
    (show 0 ≤ 1+max x 0 by have := le_max_right x 0; linarith)
  exact (hp.gap x hx).not_ge (hgap.trans hm)

end
end MayerRatios.Barrier.Weak
