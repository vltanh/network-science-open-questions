module

public import Frieze.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Frieze

variable {X I : Type}

/-- Summing path estimates amplifies the residual on the shared spine. See `lem:copies`. -/
theorem copies {I : Type} [Fintype I] (r e : I → ℝ) {S C E : ℝ} (hc : 0 ≤ C)
    (he : ∑ i, e i ≤ E) (h : ∀ i, S + r i ≤ C * e i) :
    Fintype.card I * S + (∑ i, r i) ≤ C * E := by
  have t := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at t
  exact t.trans (mul_le_mul_of_nonneg_left he hc)

/-- Weighted splitting of the anchor contribution from the residual. See `lem:split`. -/
theorem splitSquare {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    m * (x+y)^2 ≤ (m+1) * x^2 + m * (m+1) * y^2 := by
  have ht := mul_nonneg hm.le (sq_nonneg y)
  nlinarith [sq_nonneg (x-m*y)]

/-- The amplified residual and anchor difference give a variance bound. See `thm:chamber`. -/
theorem chamber {m k W C E S D V : ℝ} (hm : 2 ≤ m) (hk : 0 < k)
    (hw : 0 < W) (he : 0 ≤ E)
    (hsize : 4*m*(m+1)*C ≤ k) (hmass : 2*m*(m-1)*(m+1)*C ≤ W)
    (hs : k*S ≤ C*E)
    (hd : m*(m-1)*D ≤ (m+1)*E + 4*m*(m+1)*S)
    (hv : 2*m*V ≤ (m+1)*W*D + 2*m*(m+1)*C*E) :
    2*m^2*(m-1)*V ≤ W*((m+1)*(m+2)+m)*E := by
  have hm' : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  have control : 4*m*(m+1)*S ≤ E := by
    apply le_of_mul_le_mul_left _ hk
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*m*(m+1) by positivity)
    linarith [mul_le_mul_of_nonneg_right hsize he]
  have bridge : m*(m-1)*D ≤ (m+2)*E := by linarith
  have left := mul_le_mul_of_nonneg_left hv (show 0 ≤ m*(m-1) by positivity)
  have right := mul_le_mul_of_nonneg_left bridge (show 0 ≤ (m+1)*W by positivity)
  have endpt := mul_le_mul_of_nonneg_right hmass (show 0 ≤ m*E by positivity)
  linarith

/-- Variance control and the parity test bound the ratio of gaps. See `thm:sharpness`. -/
theorem sharpness {X : Type} {V A F : X → ℝ} {a b W m : ℝ} (hm : 2 ≤ m)
    (hw : 0 < W) (ha : IsGap V A a) (hb : IsGap V F b)
    (h : ∀ f, 2*m^2*(m-1)*V f ≤ W*((m+1)*(m+2)+m)*A f)
    (p : X) (hv : 0 < V p) (hp : W * F p ≤ 2*m*V p) :
    m*(m-1)*b ≤ ((m+1)*(m+2)+m)*a := by
  have hm' : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  obtain ⟨f,hf,eq⟩ := ha.2
  have lower : 2*m^2*(m-1) ≤ W*((m+1)*(m+2)+m)*a := by
    apply le_of_mul_le_mul_right _ hf
    rw [mul_assoc _ a, ← eq]
    exact h f
  have upper : W*b ≤ 2*m := by
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb.1 p) hw.le).trans hp
  apply le_of_mul_le_mul_left _ hw
  linarith [mul_le_mul_of_nonneg_left upper (show 0 ≤ m*(m-1) by positivity)]

end Frieze
