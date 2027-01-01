module

public import ReceiverTest.Correction

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

private theorem tangentLog (p x z : ℝ) (hp : 0 ≤ p) (hx : 0 < x) (hz : 0 < z) :
    p * Real.log x ≤ p * Real.log p + p * Real.log z + x/z - p := by
  rcases hp.eq_or_lt with rfl|hp
  · simpa using div_nonneg hx.le hz.le
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hx hz) hp)
  rw [Real.log_div (div_pos hx hz).ne' hp.ne', Real.log_div hx.ne' hz.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub p _ 1, mul_div_cancel₀ _ hp.ne'] at h1
  linarith

private theorem emptyTerm (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    (1-p) * Real.log (1-p) ≤ -p + p^2/2 + p^3 := by
  rcases hp.eq_or_lt with rfl|hp
  · norm_num
  have h := logDifference p hp (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (le_of_lt h) (by linarith : 0 ≤ 1-p)
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2-p)] at h1
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 2-p)
  nlinarith [mul_nonneg (pow_nonneg hp.le 3) (sub_nonneg.mpr hu),pow_nonneg hp.le 3]

private theorem logInc (p q : ℝ) (hp : 0 ≤ p) (hq : p ≤ q) :
    p*Real.log p ≤ p*Real.log q := by
  rcases hp.eq_or_lt with rfl|hp
  · simp
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp hq) hp.le

private theorem logProduct (p q : ℝ) :
    (p*q)*Real.log (p*q) = p*q*(Real.log p + Real.log q) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [Real.log_mul hp hq]

private theorem pointPenalty (z h : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    z*h * Real.log (z*h) - z*h ≤ z*h * Real.log z - z + z*(h-1)^2 := by
  rcases hh.eq_or_lt with rfl|hh
  · simp
  rw [logProduct]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hh)
    (mul_nonneg hz hh.le)]

private theorem jointScore (u v b x y a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (h : u+v ≤ 1/2) (hm : b*u ≤ 1) (hn : b*v ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    let m := b*u*v
    u*Real.log x + v*Real.log y + m*Real.log a - Real.log (1+x+y+a*x*y) ≤
      u*Real.log u + v*Real.log v - u - v + m*(1 + Real.log b) + (u+v)^2/2 + (u+v)^3 := by
  intro m
  let p := u+v-m
  let z := 1+x+y+a*x*y
  have mp : 0 ≤ m := by unfold m; positivity
  have mu : m ≤ u := by unfold m; nlinarith [mul_le_mul_of_nonneg_left hn hu]
  have mv : m ≤ v := by unfold m; nlinarith [mul_le_mul_of_nonneg_right hm hv]
  have pm : 0 ≤ p := by unfold p; linarith
  have pu : p ≤ u+v := by unfold p; linarith
  have zp : 0 < z := by unfold z; positivity
  have e := tangentLog (1-p) 1 z (by linarith) one_pos zp
  have f := tangentLog (u-m) x z (by linarith) hx zp
  have g := tangentLog (v-m) y z (by linarith) hy zp
  have j := tangentLog m (a*x*y) z mp (by positivity) zp
  rw [Real.log_one] at e
  rw [Real.log_mul (by positivity) hy.ne', Real.log_mul ha.ne' hx.ne'] at j
  have l : m*Real.log m = m*(Real.log b + Real.log u + Real.log v) := by
    by_cases hm : m = 0
    · simp [hm]
    have nz := mul_ne_zero_iff.mp (show b*u*v ≠ 0 from hm)
    have nb := mul_ne_zero_iff.mp nz.1
    unfold m
    rw [Real.log_mul nz.1 nz.2, Real.log_mul nb.1 nb.2]
  have h1 := logInc (u-m) u (by linarith) (by linarith)
  have h2 := logInc (v-m) v (by linarith) (by linarith)
  have h3 := emptyTerm p pm (pu.trans h)
  have h4 : p^2 ≤ (u+v)^2 := by gcongr
  have h5 : p^3 ≤ (u+v)^3 := by gcongr
  have h6 : 1/z + x/z + y/z + (a*x*y)/z = 1 := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_self zp.ne'
  change u*Real.log x + v*Real.log y + m*Real.log a - Real.log z ≤ _
  have eq : p * Real.log z = (u+v-m)*Real.log z := rfl
  have eq' : p = u+v-m := rfl
  linarith only [e,f,g,j,l,h1,h2,h3,h4,h5,h6,eq,eq']

/-- A feasible law on the outcomes of a dyad bounds the fitted log likelihood
by the Poisson criterion and the indicated penalty. See `thm:likelihood`. -/
theorem entropy (z w h k b x y a : ℝ)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hu : z*h+w*k ≤ 1/2) (hm : b*(z*h) ≤ 1) (hn : b*(w*k) ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    let u := z*h
    let v := w*k
    u*Real.log x + v*Real.log y + b*u*v*Real.log a - Real.log (1+x+y+a*x*y) ≤
      u*Real.log z + v*Real.log w - z - w + penalty z w h k b := by
  intro u v
  have joint := jointScore u v b x y a (mul_nonneg hz hh) (mul_nonneg hw hk) hb hu hm hn hx hy ha
  have hz' := pointPenalty z h hz hh
  have hw' := pointPenalty w k hw hk
  dsimp only [penalty, u, v] at *
  linarith

end ReceiverTest
