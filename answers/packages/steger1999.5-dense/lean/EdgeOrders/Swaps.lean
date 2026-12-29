module

public import EdgeOrders.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type}

/-- Absorb the interaction in the local second moment estimate. See `lem:absorb`. -/
theorem absorption (R C L a : ℝ)
    (h : R^2 ≤ C*L + C*L*a*R^2) (ha : C*L*a ≤ 1/2) :
    R^2 ≤ 2*C*L := by
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg R)]

/-- Antisymmetrize a test changing sign under each swap. See `lem:difference`. -/
theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by
  have hs' := Equiv.sum_comp σ (fun x => F x * w x)
  have ht' := Equiv.sum_comp τ (fun x => F x * w x)
  have hb := Equiv.sum_comp (τ.trans σ) (fun x => F x * w x)
  simp only [Equiv.trans_apply, hs, ht, neg_neg, neg_mul, sum_neg_distrib] at hs' ht' hb
  simp only [mixed, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  linarith

/-- Terms not joining the two swapped pairs cancel. See `lem:cross`. -/
theorem cross (k11 k12 k21 k22 u v w : ℝ) :
    let h := k11 + u + v + w
    let h₁ := k21 + v + w
    let h₂ := k12 + u + w
    let h₃ := k22 + w
    h - h₁ - h₂ + h₃ = k11 - k12 - k21 + k22 := by
  dsimp
  ring

/-- Variance and normalization constants. See `lem:constant`. -/
theorem constantMatch (n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    let m := n*d/2
    let a := (d-1)/m
    let W := m*(d-1)
    d^2/(12*n) - a^2*W/24 = (3*d^2-3*d+1)/(12*n*d) := by
  dsimp
  field_simp
  ring

end EdgeOrders
