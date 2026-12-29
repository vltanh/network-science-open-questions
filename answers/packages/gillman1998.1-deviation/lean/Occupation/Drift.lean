module

public import Occupation.Flow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Occupation

variable {V : Type}

/-- Express the variance estimate for conditional entropy as a change of mean. See `lem:drift`. -/
theorem rowDrift {X : Type} [Fintype X] (w h : X → ℝ) (a t c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) (ha : ∑ i, w i * h i = a)
    (hc : 0 < c) (hv : c ≤ 1 + t * a) (hu : ∀ i, 0 < 1 + t * h i) :
    ∑ i, w i * (1 + t * h i) * Real.log ((1 + t * h i) / (1 + t * a)) ≤
      t / c * ((∑ i, w i * (1 + t * h i) * h i) - (1 + t * a) * a) := by
  apply (rowCost w h a t c hw hone ha hc hv hu).trans_eq
  have e : (∑ i, w i * (1 + t * h i) * h i) - t * (∑ i, w i * (h i - a) ^ 2) =
      (1 + t * a) * a := by
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ = ∑ i, ((1 + 2 * t * a) * (w i * h i) - t * a ^ 2 * w i) :=
        sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ha, hone]; ring
  rw [← e]
  ring

/-- Derive the quadratic bound from an entropy budget and event probability. See `thm:quadratic`. -/
theorem quadratic {X : Type} [Fintype X] (p q : X → ℝ) (E : Set X) (n t V ε δ N : ℝ)
    (hn : 0 < n) (ht : t * V = 2 * δ) (hV : 0 < V) (hε : 0 < ε)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hN : 1 ≤ N) (hscale : 12 * N ^ 2 ≤ n * ε * δ ^ 2)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1)
    (hE : 1 / 2 ≤ mass q E) (hK : cost p q ≤ 2 * t * (n * t * V + 6 * N / ε)) :
    Real.exp (-20 * n * δ ^ 2 / V) / 4 ≤ mass p E := by
  have hscale' : 6 * N / ε ≤ n * δ / 2 := by
    apply (div_le_iff₀ hε).mpr
    have h := mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ δ by nlinarith) (mul_pos hn hε).le
    nlinarith
  have ht' : t = 2 * δ / V := (eq_div_iff hV.ne').mpr ht
  have ht₀ : 0 ≤ t := by rw [ht']; positivity
  have hk : cost p q ≤ 10 * n * δ ^ 2 / V := by
    apply hK.trans
    rw [mul_assoc n t, ht]
    calc
      _ ≤ 2 * t * (n * (2 * δ) + n * δ / 2) := by gcongr
      _ = _ := by rw [ht']; ring
  have h := changeLaw p q E (1 / 2) _ hp hq hP hQ (by norm_num) (by linarith) hk
  apply le_trans _ h
  rw [show -(10 * n * δ ^ 2 / V + Real.log 2) / (1 - 1 / 2) =
        -20 * n * δ ^ 2 / V + -(Real.log 2 + Real.log 2) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
  norm_num [div_eq_mul_inv]

end Occupation
