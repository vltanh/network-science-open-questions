module

public import Equitable.Discrepancy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Equitable

variable {V : Type} [Fintype V]

/-- A positive degree margin excludes small switches. See `lem:local`. -/
theorem localGap (m k u v q d : ℝ) (hk : 0 < k)
    (hc : k < m * (u+v-2*q)/2 + 1)
    (ha : k*(m*(u+v-2*q)-2*(k-1)) ≤ d) : 0 < d := by
  exact lt_of_lt_of_le (mul_pos hk (by linarith)) ha

/-- A large switch has a surplus after subtracting the error allowance. See `lem:large`. -/
theorem largeGap (m k u v p E d : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hs : 2*k ≤ m) (hc : 7*E < k*(u+v-2*p)/2)
    (he : 0 ≤ E) (ha : k*(m-k)*(u+v-2*p)-7*m*E ≤ d) : 0 < d := by
  have h0 : 0 < k*(u+v-2*p) := by linarith
  have h1 := pos_of_mul_pos_right h0 hk.le
  linarith [mul_pos hm (sub_pos.mpr hc), mul_nonneg (mul_pos hk h1).le
    (show 0 ≤ m-2*k by linarith)]

/-- A single linear error estimate covers every switch size. See `lem:margin`. -/
theorem margin (m k u v p q E d : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hs : 2*k ≤ m) (hp : p ≤ q) (he : 0 ≤ E)
    (hc : 4*E < m*((u+v-2*q)/2-(q-p)))
    (ha : k*m*(u+v-2*q)-k^2*(u+v-2*p)-4*k*E ≤ d) : 0 < d := by
  have h0 : 0 < (u+v-2*q)/2-(q-p) :=
    pos_of_mul_pos_right (by linarith : 0 < m*((u+v-2*q)/2-(q-p))) hm.le
  have hw : 0 ≤ u+v-2*p := by linarith
  have ha' := mul_nonneg (mul_nonneg hk.le hw) (show 0 ≤ m-2*k by linarith)
  linarith [mul_lt_mul_of_pos_left hc hk]

/-- Overlap bounds the permissible error. See `lem:obstruction`. -/
theorem obstruction (x g B z : ℝ) (hx : 0 < x) (hs : x ≤ 2*g)
    (hb : B ≤ 4*g) (hz : 7*z < x*(1-x)*B) (hp : 0 ≤ B) :
    7*z < 8*g^2 := by
  have hg : 0 ≤ g := by linarith
  have ha := mul_le_mul hs hb hp (by linarith : 0 ≤ 2*g)
  linarith [mul_nonneg (sq_nonneg x) hp]

/-- The row totals and the switched rectangles certify strict optimality. See `thm:switched`. -/
theorem switched (m k u v p q E a c a' c' i j l d : ℝ)
    (hm : 0 < m) (hk : 0 < k) (hs : 2*k ≤ m) (hp : p ≤ q) (he : 0 ≤ E)
    (hc : 4*E < m*((u+v-2*q)/2-(q-p)))
    (ha : k*m*u ≤ a) (hb : k*m*v ≤ c)
    (hd : a' ≤ k*m*q) (hf : c' ≤ k*m*q)
    (hi : i ≤ k^2*u + k*E) (hj : j ≤ k^2*v + k*E)
    (hl : k^2*p - k*E ≤ l) (h : d = a+c-i-j-a'-c'+2*l) : 0 < d := by
  apply margin m k u v p q E d hm hk hs hp he hc
  linarith

end Equitable
