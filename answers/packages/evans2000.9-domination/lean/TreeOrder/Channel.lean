module

public import TreeOrder.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeOrder

variable {V : Type}

/-- Complete a partial sign-preserving channel by drawing fair signs. See `lem:filling`. -/
theorem filling {I J : Type} [Fintype I] [Fintype J] (a b : I → ℝ) (c d : J → ℝ)
    (R : I → J → ℝ) (hR : ∀ i j, 0 ≤ R i j) (hr : ∀ i, ∑ j, R i j ≤ 1)
    (hm : ∀ j, ∑ i, a i * R i j ≤ c j) (hb : ∀ j, ∑ i, b i * R i j = d j)
    (he : ∑ i, a i = ∑ j, c j) (hp : 0 < ∑ i, a i * (1 - ∑ j, R i j)) :
    Garbles a b c d := by
  have sum_div {T : Type} [Fintype T] (f : T → ℝ) (S' : ℝ) : (∑ i, f i) / S' = ∑ i, f i / S' := by
    simp only [div_eq_mul_inv, sum_mul]
  let r i := 1 - ∑ j, R i j
  let D j := c j - ∑ i, a i * R i j
  let S := ∑ i, a i * r i
  change 0 < S at hp
  have hs : ∑ j, D j = S := by
    simp only [D, S, r, mul_sub, mul_one, mul_sum, sum_sub_distrib]
    rw [he, sum_comm (f := fun j i => a i * R i j)]
  let K i (u : Bool) j (v : Bool) := (if u = v then R i j else 0) + r i * D j / (2 * S)
  refine ⟨K, ?_, ?_, ?_⟩
  · intro i u j v
    have h₁ : 0 ≤ r i := sub_nonneg.mpr (hr i)
    have h₂ : 0 ≤ D j := sub_nonneg.mpr (hm j)
    exact add_nonneg (by split <;> [exact hR i j; exact le_rfl]) (by positivity)
  · intro i u
    have heq (j : J) : K i u j true + K i u j false = R i j + r i * D j / S := by
      cases u <;> simp [K] <;> ring
    simp only [heq, sum_add_distrib, ← sum_div, ← mul_sum, hs]
    rw [mul_div_cancel_right₀ _ hp.ne']
    dsimp [r]
    ring
  · intro s j v
    have heq (i : I) :
        (a i + spin s * b i) * K i true j v + (a i - spin s * b i) * K i false j v =
          a i * R i j + spin s * spin v * (b i * R i j) + a i * r i * D j / S := by
      cases s <;> cases v <;> simp [K, spin] <;> ring
    simp only [heq, sum_add_distrib, ← sum_div, ← mul_sum, hb]
    rw [← sum_mul, show (∑ i, a i * r i) = S from rfl, mul_div_cancel_left₀ _ hp.ne']
    dsimp [D]
    ring

/-- Carry a randomized positive-sign test back through the channel. See `lem:test`. -/
theorem testing {I J : Type} [Fintype I] [Fintype J] (a b : I → ℝ) (c d : J → ℝ)
    (p q : ℝ) (f : J → ℝ) (u : I → ℝ) (h : Garbles a b c d)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hu : ∀ i, 0 ≤ u i)
    (hpos : ∀ i, p*b i - q*a i ≤ u i) (hneg : ∀ i, -p*b i - q*a i ≤ 0) :
    ∑ j, (p*d j - q*c j) * f j ≤ ∑ i, u i := by
  obtain ⟨K,hK,hrow,hcol⟩ := h
  let g i v := ∑ j, K i v j true * f j
  have hg (i : I) (v : Bool) : 0 ≤ g i v ∧ g i v ≤ 1 := by
    constructor
    · exact sum_nonneg fun j _ => mul_nonneg (hK i v j true) (hf j).1
    · rw [← hrow i v]
      exact sum_le_sum fun j _ =>
        (mul_le_of_le_one_right (hK i v j true) (hf j).2).trans (le_add_of_nonneg_right (hK i v j false))
  have hc (s : Bool) :
      ∑ j, (c j + spin s * d j) * f j =
        ∑ i, ((a i + spin s * b i) * g i true + (a i - spin s * b i) * g i false) := by
    have hh (j : J) := hcol s j true
    simp only [show spin true = 1 by rfl, mul_one] at hh
    simp only [← hh, sum_mul]
    rw [sum_comm]
    simp only [g, mul_sum, add_mul, mul_assoc, sum_add_distrib]
  have h₁ := hc true
  have h₂ := hc false
  have hs : (∑ j, (p*d j - q*c j) * f j) =
      ∑ i, ((p*b i - q*a i) * g i true + (-p*b i - q*a i) * g i false) := by
    simp only [spin, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul,
      sub_mul, add_mul, mul_assoc, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
      ← mul_sum] at h₁ h₂ ⊢
    linarith only [congrArg (fun z : ℝ => (p-q)*z) h₁, congrArg (fun z : ℝ => (p+q)*z) h₂]
  rw [hs]
  refine sum_le_sum fun i _ => ?_
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (hneg i) (hg i false).1)).trans
    ((mul_le_mul_of_nonneg_right (hpos i) (hg i true).1).trans
      (mul_le_of_le_one_right (hu i) (hg i true).2))

end TreeOrder
