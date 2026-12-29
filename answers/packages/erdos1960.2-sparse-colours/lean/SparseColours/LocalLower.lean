module

public import SparseColours.GaussianCost

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ : ℝ}
open Real (sqrt exp)

open Filter Topology

variable {V : Type} [Fintype V]

lemma inner_step (hv : Enclosure V q r Γ C μ) (hn : 4 ≤ Fintype.card V)
    {b A : ℝ} (hm : |(m:ℝ)-μ| ≤ radius b A * Fintype.card V) :
    m < Γ*Fintype.card V := by
  have h₁ := (abs_le.mp hm).2
  have h₂ : radius b A ≤ 1/2 := min_le_left _ _
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have hh : (m:ℝ) < (Γ:ℝ)*Fintype.card V := by
    linarith only [h₁,h₃,hv.upper,cast_pos (V:=V) (by omega)]
  exact_mod_cast hh

lemma lower_point (hq : 3 ≤ q) (hC : 0 < C) (hv : Enclosure V q r Γ C μ)
    (hn : 4 ≤ Fintype.card V) (hs : (margin C+1)*sqrt (Fintype.card V) ≤ Fintype.card V/8) :
    let n : ℝ := Fintype.card V
    let D := bandwidth C
    let b := baseFlux Γ
    let A := tube Γ D
    let K := exponent b A
    sqrt n ≤ radius b A*n → |(m:ℝ)-μ| ≤ radius b A*n →
      (exp (-K)*seedMass Γ D)*exp (-K*((m:ℝ)-μ)^2/n) / sqrt n ≤ atom V q r m := by
  intro n D b A K hn' hm
  obtain ⟨h,β,t,hh,h₀,hβ,ht,h₁,h₂⟩ := centre_seed hv hn hC hs
  have hp : 2 ≤ Fintype.card V := by omega
  have hp' : 0 < n := cast_pos hp
  have hb : 0 < b := by unfold b baseFlux; positivity
  have hD : 0 < D := bandwidth_pos _
  have ha : 0 < A := tube_pos Γ hD
  have hm' := inner_step hv hn hm
  let z := |(m:ℝ)-μ|
  let k := |(m:ℝ)-h|
  let T := A*(sqrt n+z)
  have hz : 0 ≤ z := abs_nonneg _
  have hk : k ≤ z + D*sqrt n := (abs_sub_le _ μ _).trans
    (add_le_add le_rfl ((abs_sub_comm _ _).le.trans h₀))
  obtain ⟨hk',ht'⟩ := tube_bound hD hz hk h₁
  have hpβ : 0 < β := (mul_pos hb hp').trans_le hβ
  have hw : 0 ≤ T := by unfold T; positivity
  have hT : 2*T ≤ β := (tube_small ha hp' hm hn').trans hβ
  refine le_trans ?_ (carry_atom hq r hp hpβ hw hT hh hm' (hm'.trans hv.full) ht')
  have he := travel_exponent hp' hb ha hz hβ hk'
  change k * (4*T/β) ≤ K + K*z^2/n at he
  have he' : exp (-K) * exp (-K*((m:ℝ)-μ)^2/n) ≤ exp (-(k * (4*T/β))) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold z at he
    rw [sq_abs] at he
    linear_combination he
  have hw' : 0 ≤ seedMass Γ D / sqrt n := by
    have := distinct_pos Γ
    unfold seedMass
    positivity
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul he' h₂ hw' (Real.exp_pos _).le)


lemma local_fin (hq : 3 ≤ q) (hC : 0 < C) (hv : Enclosure (Fin n) q r Γ C μ)
    (hn : 4 ≤ n) (hs : (margin C+1)*sqrt n ≤ n/8) :
    let D := bandwidth C
    let b := baseFlux Γ
    let A := tube Γ D
    let K := exponent b A
    sqrt n ≤ radius b A*n → |(m:ℝ)-μ| ≤ radius b A*n →
      (exp (-K)*seedMass Γ D)*exp (-K*((m:ℝ)-μ)^2/n) / sqrt n ≤ atom (Fin n) q r m := by
  have hh := lower_point (m:=m) hq hC hv (by simpa) (by simpa using hs)
  rw [Fintype.card_fin] at hh
  exact hh

theorem local_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      c * Real.exp (-C * ((m:ℝ) - meanAt q n r)^2 / n) / Real.sqrt n ≤ p ∧
        p ≤ C / Real.sqrt n := by
  obtain ⟨Γ,B,hB,hv⟩ := enclosures hq R
  obtain ⟨U,hU,hu⟩ := simple_atom Γ
  let D := bandwidth B
  let b := baseFlux Γ
  let A := tube Γ D
  let K := exponent b A
  have hD : 0 < D := bandwidth_pos _
  have hb : 0 < b := by unfold b baseFlux; positivity
  have ha : 0 < A := tube_pos Γ hD
  have hδ := radius_pos hb ha
  have hM : 0 < seedMass Γ D := by have := distinct_pos Γ; unfold seedMass; positivity
  refine ⟨exp (-K)*seedMass Γ D,max U K,radius b A,by positivity,lt_max_of_lt_left hU,hδ,?_⟩
  filter_upwards [hv,eventually_ge_atTop 4,root_scale 1 hδ,
    root_scale (margin B+1) (by norm_num : (0:ℝ) < 1/8)] with n h hn hl hs
  intro r hr m hm p
  have hh := h r hr
  have hm' := inner_step hh (by simpa) (m:=m) (A:=A) (b:=b) (by simpa using hm)
  constructor
  · refine le_trans ?_ (local_fin hq hB hh hn (by linarith only [hs])
      (by simpa using hl) hm)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_monotone
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) (sq_nonneg _)) (by positivity)
  · have he := hu (V:=Fin n) (by simpa) q hq r m hm'.le (hm'.trans hh.full)
    rw [Fintype.card_fin] at he
    exact he.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end SparseColours.Occ
