module

public import FlowBisection.Obstruction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FlowBisection



/-- Sparse low vertices and isolated hubs give a strict boundary margin. See `lem:small`. -/
theorem smallBoundary (d l h t e : ℝ) (hd : 20 ≤ d)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hs : 0 < l+h)
    (he : 2*e ≤ d*l/20+2*l) (ht : t ≤ d*l/3+(d-1)*h/2) :
    (d+1)*t < d*(d*(l+h)-t-2*e) := by
  have hd0 : 0 < d := by linarith
  have c : 1 < d*(17*d/60-7/3) := by
    nlinarith [mul_nonneg (show 0 ≤ d-20 by linarith) hd0.le]
  have f := mul_le_mul_of_nonneg_right c.le hl
  have g := mul_le_mul_of_nonneg_right (show 1 ≤ (d+1)/2 by linarith) hh
  linarith [mul_le_mul_of_nonneg_left he hd0.le,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*d+1 by linarith)]

/-- A low error set contains a strict improvement. See `lem:flip`. -/
theorem improving (s : Finset ℕ) (a t u : ℕ → ℝ) (d : ℝ)
    (hd : 20 ≤ d) (hne : s.Nonempty)
    (ha : ∑ i ∈ s, a i ≤ (s.card : ℝ)*d/20)
    (ht : ∀ i ∈ s, t i ≤ d/3) (hu : ∀ i ∈ s, u i ≤ 1) :
    ∃ i ∈ s, a i + t i + u i < d/2 := by
  by_contra! h
  have hsum : ∑ _ ∈ s, d/20 < ∑ i ∈ s, a i := by
    apply sum_lt_sum_of_nonempty hne
    intro i hi
    linarith [ht i hi, hu i hi, h i hi]
  rw [sum_const, nsmul_eq_mul] at hsum
  linarith

/-- The spectral and transport inequalities ensure strict dominance. See `lem:cert`. -/
theorem certificate (n d b x t c : ℝ) (hn : 0 < n) (hd : 0 < d)
    (hx : 0 < x) (hb : 256*(d+1)*b < n*d)
    (hgap : d*x ≤ 256*c) (hflow : loss n d b x t ≤ n*d*c) :
    t < c := by
  unfold loss at hflow
  by_contra! ht
  have hs := mul_lt_mul_of_pos_right hb hx
  have hc := mul_le_mul_of_nonneg_left hgap hn.le
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ (d+1)*n by positivity)
  linarith

/-- Strict internal boundary dominance certifies an exchange. See `lem:exchange`. -/
theorem exchange (cut b t u c e : ℝ)
    (hc : t < c) (he : u < e) (hcut : b+c+e ≤ cut+t+u) : b < cut := by
  linarith

end FlowBisection
