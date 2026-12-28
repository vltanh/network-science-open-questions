module

public import TopOrder.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopOrder

set_option maxHeartbeats 850000 in
/-- A discriminant criterion for strict log concavity of a bidiagonal transform. See `lem:half`. -/
theorem halfStep (l x y z a b c d f g : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hp : l*y ≤ x^2) (hq : x*z ≤ y^2) (hr : 0 < c^2-a*f)
    (hs : (2*c*d-a*g-b*f)^2 < 4*(c^2-a*f)*(d^2-b*g)) :
    (a*x+b*l)*(f*z+g*y) < (c*y+d*x)^2 := by
  have h1 : (a*x+b*l)*y ≤ x*(a*y+b*x) := by
    linarith only [mul_le_mul_of_nonneg_left hp hb]
  have h2 : (f*z+g*y)*x ≤ y*(f*y+g*x) := by
    linarith only [mul_le_mul_of_nonneg_left hq hf]
  have bound : (a*x+b*l)*(f*z+g*y) ≤ (a*y+b*x)*(f*y+g*x) := by
    apply le_of_mul_le_mul_left _ (mul_pos hx hy)
    linarith only [mul_le_mul h1 h2 (by positivity) (by positivity)]
  apply lt_of_le_of_lt bound
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(c^2-a*f) by positivity)
  linarith only [sq_nonneg (2*(c^2-a*f)*y+(2*c*d-a*g-b*f)*x),
    mul_lt_mul_of_pos_right hs (show 0 < x^2 by positivity)]

/-- A power series coefficient ratio from its difference identity. See `lem:ratio`. -/
theorem coefficientRatio (l u p q b : ℝ) (hl : 0 < l) (hu : 1 ≤ u) (hq : 0 < q)
    (he : p/q = l/u + 3*(1-b/q)) (hb : l*b ≤ 4*(u-1)*(q-b)) :
    l/u + 3*l/(l+4*(u-1)) ≤ p/q := by
  have h : 0 < l+4*(u-1) := by linarith
  rw [he, one_sub_div hq.ne']
  apply add_le_add_right
  field_simp
  linarith

/-- Monotonicity of the loss as the two ratios increase. See `lem:loss`. -/
theorem lossMono (a b c u v t s : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : u ≤ v) (ht : 0 < t) (hs : t ≤ s)
    (hd : 2*c*t ≤ 5*(a+b*t)) :
    loss a b c u t ≤ loss a b c v s := by
  have hv' : 0 ≤ v := hu.trans hv
  have hs' : 0 < s := ht.trans_le hs
  have d1 : 0 < a+(b+c*u)*t := by positivity
  have d2 : 0 < a+(b+c*v)*s := by positivity
  unfold loss
  rw [div_le_div_iff₀ d1 d2]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hd)) hs'.le,
    mul_nonneg (mul_nonneg ha (show 0 ≤ 2+5*u by positivity)) (sub_nonneg.mpr hs)]

set_option maxHeartbeats 850000 in
/-- The last two loss fractions are strictly ordered. See `lem:last`. -/
theorem lastLoss (k : ℝ) (hk : 2 ≤ k) :
    (2+5*near k) / (middle k (k+1)+far k (k+1)*near k) < 5 / far k (k+2) := by
  have hn : 0 < near k := by
    unfold near
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hc : 0 < far k (k+2) := by unfold far; exact mul_pos (by linarith) (by linarith)
  have hd : 0 < far k (k+1) := by unfold far; exact mul_pos (by linarith) (by linarith)
  have hb : 0 < middle k (k+1) := by
    unfold middle
    exact mul_pos (by norm_num) (add_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith)))
  rw [div_lt_div_iff₀ (by positivity) hc]
  have h : 0 < 3*k-1 := by linarith
  have hk0 : 0 < k := by linarith
  unfold middle far near
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 850000 in
/-- The only overlapping minor of the safe transform with a negative summand. See `lem:crossing`. -/
theorem crossing (k i : ℝ) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    4*i^2*(far k (i+1)-5) < (middle k i-2)*(middle k (i+1)-2) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ k = 2+x := ⟨k-2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ i = 1+y := ⟨i-1, by linarith, by ring⟩
  unfold far middle
  rw [← sub_pos]
  ring_nf
  positivity

/-- Ordered diagonal losses imply strictly ordered pairwise losses. See `lem:compare`. -/
theorem compareLoss (a b c d f g x y u t s : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 < f) (hg : 0 ≤ g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : u ≤ t) (ht : 0 < t) (hs : t ≤ s)
    (hp : 2*c*t ≤ 5*(a+b*t)) (hq : 2*g*t ≤ 5*(d+f*t))
    (hr : (2+5*x*t)*(d+(f+g*(y*t))*t) < (2+5*y*t)*(a+(b+c*(x*t))*t)) :
    loss a b c (x*u) t < loss d f g (y*t) s := by
  have h1 := lossMono a b c (x*u) (x*t) t t ha hb hc (mul_nonneg hx hu)
    (mul_le_mul_of_nonneg_left hv hx) ht le_rfl hp
  have h2 := lossMono d f g (y*t) (y*t) t s hd hf hg (by positivity) le_rfl ht hs hq
  refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h2)
  unfold loss
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hr ht]

end TopOrder
