module

public import FiberBound.Ideal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

lemma ratio_tangent (r c x : ℝ) (hc : 0 < c) (hr : c ≤ r) (hx : x ≤ r) :
    x/(2*r-x) + oneIf (x = 0) ≤
      c/(2*r-c) + (2*r / (2*r-c)^2) * (x-c) + (3/c^2) * (x-c)^2 := by
  have hr0 : 0 < r := hc.trans_le hr
  have hc0 : 0 < 2*r-c := by linarith
  have hx0 : 0 < 2*r-x := by linarith
  have he : x/(2*r-x) = c/(2*r-c) + (2*r / (2*r-c)^2) * (x-c) +
      (2*r/((2*r-x)*(2*r-c)^2))*(x-c)^2 := by
    field_simp
    ring
  have hk : 2*r/((2*r-x)*(2*r-c)^2) ≤ 2/c^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : r*c^2 ≤ (2*r-x)*(2*r-c)^2 := by gcongr <;> linarith
    linarith
  have hz : oneIf (x = 0) ≤ (1/c^2)*(x-c)^2 := by
    by_cases h : x = 0
    · rw [yes h,h]
      field_simp
      linarith
    · rw [no h]; positivity
  rw [he]
  have h3 : 3 / c^2 = 2/c^2 + 1/c^2 := by ring
  rw [h3]
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (x-c))]

variable [Fintype Q]

def profile (R : Finset Q) :=
  center R / (2*R.card-center R) + (3 / (center R)^2)*R.card

lemma center_pos {R : Finset Q} (hr : 0 < R.card) : 0 < center R := by
  have hq := hr.trans_le (card_le_univ _)
  unfold center
  positivity

lemma mean_profile {R : Finset Q} (hr : 1 < R.card) (σ : Equiv.Perm Q) :
    (𝔼 τ, ratio R σ τ) + (𝔼 τ, oneIf (meet R σ τ = 0)) ≤ profile R := by
  have hc := center_pos (show 0 < R.card by omega)
  have he (τ : Equiv.Perm Q) (_ : τ ∈ univ) := ratio_tangent _ _ _ hc (center_le R hr)
    (meet_le R σ τ)
  simp_rw [ratio_eq]
  rw [← expect_add_distrib]
  refine (expect_le_expect he).trans ?_
  rw [expect_add_distrib,expect_add_distrib, ← mul_expect, ← mul_expect,expect_sub_distrib,
    Fintype.expect_const,Fintype.expect_const]
  have hm : (𝔼 τ, meet R σ τ) = center R := by
    rw [expect_eq_sum_div_card,card_univ,mean_meet,mul_div_cancel_left₀]
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm Q)).ne'
  rw [hm,sub_self,mul_zero,add_zero]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ (by exact_mod_cast Fintype.card_pos),mul_comm]
  exact var_meet R hr σ

variable {N : Type} [Fintype N]

omit [Fintype Q] in
lemma common_mean (u : N ↪ Q) (R : Finset N) :
    (𝔼 a, ((common u R a).card:ℝ)) = center R := by
  have he (σ : Equiv.Perm N) :
      (𝔼 τ, ((common u R (σ,τ)).card:ℝ)) = center R := by
    simp only [common,card_map]
    rw [expect_eq_sum_div_card,card_univ]
    change (∑ τ, meet R σ τ) / _ = _
    rw [mean_meet,mul_div_cancel_left₀]
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm N)).ne'
  rw [← univ_product_univ,expect_product]
  simp only [he,Fintype.expect_const]

variable [Nonempty N] [Nonempty Q]

lemma mixture_bound (u : N ↪ Q) (R : Finset N) (hr : 1 < R.card)
    (hq : R.card < Fintype.card Q) (Z : Equiv.Perm Q → Finset Q)
    (hz : ∀ σ, (Z σ).card ≤ (R.map u).card) :
    (𝔼 a, 𝔼 π, trials (R.map u) (chosen (common u R a) π)
      (accepts (chosen (common u R a) π) Z)) ≤
      profile R + 3*error (R.map u) := by
  let J := R.map u
  let f := selector J Z
  have hq' : J.card < Fintype.card Q := by simpa [J]
  have hj : J.Nonempty := (card_pos.mp (show 0 < R.card by omega)).map
  have he (σ : Equiv.Perm N) (_ : σ ∈ univ) (τ : Equiv.Perm N) (_ : τ ∈ univ) :=
    rotated (common_le u R (σ,τ)) hq' Z hz (common_card u R σ τ)
  rw [← univ_product_univ,expect_product]
  refine (expect_le_expect (fun σ hs => expect_le_expect (he σ hs))).trans ?_
  have he' (σ τ : Equiv.Perm N) : common u R (σ,τ) = ∅ ↔ meet R σ τ = 0 := by
    simp [common,meet]
  simp only [he',expect_add_distrib,Fintype.expect_const]
  have hσ := lift_bound u R (card_pos.mp (by omega)) f (selector_mem hj Z)
  have hv := expect_le univ_nonempty (fun σ _ => mean_profile hr σ)
  rw [expect_add_distrib] at hv
  change ((𝔼 σ, 𝔼 τ, blur J (agrees f) (liftFlag u σ) (liftFlag u τ)) +
    3*error J + _) ≤ _
  change (𝔼 σ, 𝔼 τ, blur J (agrees f) (liftFlag u σ) (liftFlag u τ)) ≤ _ at hσ
  change _ ≤ profile R + 3*error J
  linarith

end Layer

end FiberBound
